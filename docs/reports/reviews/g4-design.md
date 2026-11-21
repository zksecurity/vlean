# G4 measurement design review (at c377fb6)

**Verdict:** the targets and the 10,240 MiB K ceiling can stay. The count design is not ready. The top-30 certainty stratum, sampling strata keyed on cap type and a Wilson-interval projection would produce an interval too wide to mean anything, and the evidence underneath the plan is weaker than the records make it look. Seven of the findings are inexpensive to fix before measurement starts.

**State note:** workers have already started. HEAD is now `e89e3b9`, two commits past `c377fb6`. Those commits add `scripts/judgment-split-demo.py` and archive the dependency graph as `docs/reports/judgment-split/syntactic-dependencies.json.gz`, which is byte-identical to `target/s3/depgraph.json`. There are also uncommitted edits to the script and to `crates/vlean-plan/examples/judgment_cut.rs`. While I reviewed, a G4 Link worker under `target/g-run/g4/…` and another worktree's PhaseA workers were running on the host, so "one proof at a time" was not true host-wide. Where the script already reflects a finding, I say so.

**Evidence used:**
- `certificate-reuse/init-units.ndjson.gz` and `first-scan-blockers.ndjson.gz`.
- The saved graph. Its strict closure reproduces 37,664 exactly.
- Every retry record in `certificate-reuse/scan-passes.tar.gz` and `raised-cap-retry/units.tar.gz`.
- `blocker-timings.tsv`, the two census reports, and `select.rs`/`cut.rs` at HEAD.

## Blocking findings

**1. "Resource-limit / default-cap hit" means 32,768 live rows, not "too big to prove".**
- The S3 first pass capped recording at 32,768 live rows, 120 s and 1,350 MiB (`full-estimate.json`). That is about 8× below the 250,000-row proof budget. The largest unit that passed has 33,046 rows.
- All 4,073 capped units have later retry records:
  - 2,752 completed at 250k rows or fewer.
  - 35 completed above 250k.
  - 1,286 failed. 1,129 of those were only ever tried with less than 60 s (`pass1c` used 20 s).
- If the old records hold up, raising the recording cap alone takes 37,664 to about 49,585. Splitting the 35 large units adds about 1,732 more, to about 51,317.
- **Consequence:** compared against S2's 37,397 and S3's 37,664, the G4 delta will be mostly a recording-cap effect, and could be misattributed to judgment splitting.
- **Fix:** split the reported delta into three parts:
  - (a) units of 250k rows or fewer that now record and fit whole;
  - (b) units that only enter because of a measured split;
  - (c) units recovered by a longer deadline.

**2. Most of the count is in joint blocking, so top 30 plus 10 random units per cap type cannot bound it.**
- Only 128 of the 4,073 capped units have no capped ancestor. 3,945 free nothing on their own, and the "sole" counts sum to just 1,718.
- Fitting the top 30 by sole count frees 2,498 declarations jointly (+6.6%). The remaining roughly 19,800 excluded declarations each need several blockers: 3,813 excluded units have 50 or more capped ancestors.
- To free the declarations with 10 or fewer capped ancestors you already need 3,496 capped units.
- The draft `choose_sample()` takes 10 per stratum from strata of 3,640, about 385 and 7 units. A 10/10 result gives p in [0.72, 1] (Wilson). Pushed through 50-ancestor closures, that interval covers almost the whole range from 37.7k to 60k.
- **Fix:** see the revised design below.
  - Stratify by prior outcome, not by first-pass cap type.
  - Re-record the prior-success stratum exhaustively. It is cheap.
  - Sample only the prior-failure stratum.
  - Project by propagating through the graph, not by scaling a proportion.

**3. The "saved recordings" for the three targets do not exist, and their row counts are from an older recorder.**
- §10.22 says 22756 "has a saved 221,112-row recording". The census scratch directory is gone. The only file on disk is `target/init-certificates-v9/part0/22756.bin`, an obsolete v9 file of 492 KB from Nov 17.
- The 221,112, 444,282 and 391,362 figures come from a recorder built before S3 (2026-11-19 15:17). Two kinds of change came after it:
  - S3 itself: 5% shrink on blockers, 32% on 18394, and slower emission for large units.
  - Later recorder edits: `6aae57c` and `6d5fa31`.
- On the S3-era raised pass, 26605 and 13263 both hit the 20 s wall limit.
- **Fix:** treat all three as un-recorded. The first G4 measurement on the current binary is the baseline. Make the records say "pre-S3 census count" and drop the word "saved".

**4. None of the hard targets is a lone run, and none affects the count.**
- Closures on the saved graph, with unblocking from `first-scan-blockers`:

  | Target | Closure units / declarations | Capped units in closure | Unblocks |
  |---|---|---|---|
  | 22756 | 19 / 36 | 22753, 22754, 22755 (the `noConfusion`/`inj` chain; old raised rows 45k, 90k, 120k) | 0 |
  | 26605 | 1,401 / 1,567 | 941, 1133, 1191, 1274, 1417, 1506 | 4 transitive (0 sole) |
  | 13263 | 1,435 / 1,627 | the same six plus 6352 (about 120k rows, 10–42 s) | 65 transitive (0 sole) |

- The union of all three closures is 1,485 units and 1,683 declarations. 1,441 of those units are among the first 3,450.
- So each publication is roughly a 1,400-unit S3-scale run that re-records 6–7 capped ancestors.
- No proved strict base exists under current pins. The S3 3,450-unit root used K/L pins that have since been superseded twice (G2, then decision 98). "Extend a proved strict base" is therefore not available for Init.
- **Fixes:**
  - Plan 26605 and 13263 together in one E-rooted selection: one root, two target openings verified. Separate runs pay for the shared 1,400 units twice, roughly 40–60 extra minutes.
  - Run 22756 first and alone; its closure is tiny.
  - Say explicitly that these three are demonstrations worth about 0 to 3 declarations of count.
  - If one split case should also move the count, add 1529 (259,173 S3 rows, 534 transitive dependents, a minimal split).
  - Count-relevant alternatives: 4320/4321 (265–270k rows, about 3,672 transitive dependents each) or 5747 (305k rows).

**5. 22756 may not split at all under these budgets.**
- 221,112 rows is below 250,000.
- With X = 152,655 expressions, the formula gives 75.5M cells, about 9,760 MiB, which is under 10,240. Actual padding should be roughly 70–80M cells, right at the 79,953,920-cell ceiling.
- The outcome is close to a coin flip between "fits one proof" and a split. If it fits whole, it is the largest single K memory event in the run, with nothing to show for the split.
- **Fix:** decide in advance. If it fits, record that as its measured result and add a forced-split run at a lower K ceiling (for example 6,144 MiB) purely as the demonstration. Keep 10,240 for the count, which stays comparable with S2/S3.

## Important findings

**6. "Evidenced" mixes four kinds of provenance.**
- First-pass successes: `init-full/summary.json` reports commit `d146c59` with a dirty tree, while DESIGN says `f62ed46`. Only 8,142 of 54,474 were reconfirmed on the reviewed binary.
- Old raised-cap successes: mostly `5ebea3f`, before S3. Rows are 5–100% larger; Int.mul_add, for example, is 80,490 there against 40,424 later.
- The `raised-prefix`, `final-base-ok`, `after-proof5` and `after-decode-long` passes have no `summary.json`, so their commit is unknown.
- Current-binary G4 records.
- **Fix:** give every unit an evidence tag: `{first-pass, prior-raised@commit, current-replay, current-fit-measured, current-split-measured, untried}`. Only count current-binary results, or the first-pass tier explicitly labelled as such, as "evidenced". Never count unknown-commit records.

**7. Recording deadlines.**
- The planner's `Source::emit` has no wall-clock limit. The only bound is the scope deadline of the whole plan, and when it fires every measurement in that plan is lost.
- A recording that hits the 250k limit is re-emitted at `--record-rows`, so large units are recorded twice.
- In the draft script, `--measure-sample` uses 150 s. Top-30 unit 7675 needed 199 s for 3,214 rows (2493 needed 62 s). It would be classed as a "recorder failure" even though it is known to succeed.
- **Fixes:**
  - Pre-screen every capped unit in a selection with `coverage.py --keep` under a per-unit deadline, and feed those outcomes to the planner. Units that don't finish should then never reach the planner.
  - Set the recorder deadline from each unit's prior wall time × 2, floor 240 s.
  - Record a timeout as "untried at deadline D", not as "failure".

**8. Cut search time is unbounded and unmeasured above 3k-row sources.**
- `split_measured` takes 32 candidates per iteration by evenly spaced stride. Each `materialize` clones the whole source certificate, then replays and builds full K traces. If none of the 32 is feasible, the second pass walks all remaining candidates; 26605 has about 167k judgment rows.
- The stride rarely hits the few spine judgments with large exclusive size, so iterations remove modest cones.
- The G3 timings (≤8.8 s) were measured on sources of 2,900–3,200 rows.
- The draft gives the cut 60 s in sample mode and 360 s for targets. Under 60 s, 18394 (538,877 rows, in the top 30) and the 35 large units will time out, and the draft classes that as "other failure".
- **Fixes:**
  - Measure seconds per `materialize` and the number of iterations on 22756 before launching 26605 and 13263.
  - Record iterations, candidates materialized and the cut's own deadline outcome.
  - Classify a timeout as "cut search deadline", separate from "no feasible cut" and "indivisible".

**9. The K ceiling is uncalibrated in the range where it will bind.**
- The 112 B/cell figure was fitted on ordinary batches: 71.5M cells measured 7.58 GiB against an estimate of about 9.34 GiB. The largest S3 K was 7.71 GiB.
- Judgment pieces have only been measured up to 1.2M cells (about 1.78 GiB). Pieces in the 20–80M-cell range have a different table mix: Poseidon2, open-expression tables and openings.
- **Fix:** treat the first large piece proof as the calibration. Record actual cells, estimated MiB and scope peak, and keep the existing actual-cell check before every proof. If it overshoots, rerun that unit at a smaller `--memory-mib`; don't raise the ceiling.
- Also assert in every record that the K/L/J0/J pins equal `docs/reports/g3-keys.json`. Older roots must not be counted as joined proof coverage.

**10. Host contention.**
- The host has 30 GiB, no swap and about 18 GiB available while other agents run.
- The draft runs plans in a 14 GiB scope and the pipeline in a 14 GiB parent scope, but workers run in sibling scopes via the `systemd-run` wrapper. The parent's `RuntimeMaxSec=3600` kill does not stop them, so orphaned K/L workers can overlap the next step.
- Coverage pre-screening, at 3 or more workers × 3 GiB, must never overlap a K proof.
- **Fixes:**
  - Take a host-wide lock (`flock`) for proofs and for the planner.
  - Stop the worker units explicitly when a run times out.
  - Log load average and the other active scopes in every timing record. Peaks and seconds measured under contention are not comparable with S3.

**11. Graph edges.**
- The count graph is a syntactic stand-in. The planner adds imports discovered during replay.
- **Fixes:**
  - In every executable plan, assert that each replay-discovered import lies inside the syntactic transitive closure, and report any violation.
  - When a plan fails with "strict dependency selection", add the missing unit and retry once.
  - Fix the counting rule now: count by name (59,979). Shared addresses (12,671 declarations) are counted per name, and only admitted units count.

## Minor findings

- **Two blocker rankings.** "Top 30 blockers" is ambiguous:
  - The companion ranking (`blocker-timings.tsv`, pre-S3 records): all 30 are measured, 19 fit, 11 exceed 250k.
  - The S3 `first-scan-blockers` ranking, which the draft uses: only 2 units overlap with the companion list, and most units are 30–60k rows. 18394 needs a split, and 20063 (222k) and 19751/31081 (246.6k) are borderline.

  Name the source. Consider measuring all 128 frontier units instead of 30: it frees 2,864 rather than 2,498 jointly.
- **Repacking only affects time and batch projections.** It doesn't change coverage: in the prior records no unit of 250k rows or fewer comes out above 10,240 MiB on the formula. Label it that way.
- **Fixed axiom policy.** The verify policy allowlists the target's own axiom set. Record that set, because the earlier demonstrations used an empty allowlist.
- **Time projections.** The prior-success stratum adds about 260M old-recorder rows, about 4.4× the eligible volume. Any proof-time projection for the full count is around 40–50 h, so the count must stay replay/fit-evidenced and must not claim proof coverage.

## Revised count design (bounded)

1. **Stratum P (prior raised success, 2,787 units):** re-record exhaustively on the current binary, recording only.
   - Caps: 2,097,152 rows, deadline max(240 s, 2 × prior wall), 3 GiB, 4–6 workers, never overlapping proofs.
   - Prior worker wall time was 28,622 s, so expect about 1.5–2 h.
   - Measure actual padded cells only where the formula exceeds about 8,000 MiB.
   - Cut-cost the 35 units above 250k under their own deadline, or a fixed-seed subset of about 8 if time is short.
   - This turns roughly 11.9k projected declarations into evidenced ones.
2. **Stratum F (prior failure, 1,286 units):**
   - Fixed-seed sample of about 30, at 600 s with 3 workers: at most about 100 min.
   - Sub-stratify into "tried <60 s" and "tried ≥60 s" or memory-limited.
3. **Report three tiers:**
   - **Evidenced:** strict closure from E over current-binary results, with first-pass successes tagged separately. This is also the lower bound with every unmeasured F unit failing.
   - **Projected:** Monte Carlo over the graph, with p_F drawn from a Beta posterior per sub-stratum, giving a 2.5–97.5% interval. Also give the deterministic upper bound (all F units succeed) and a namespace-cluster variant, because deadline failures cluster in String.Decode, BitVec and IntN. The F closure contains at most 8,662 declarations, which caps the interval width.
   - **Joined proof coverage:** only roots proved under the current pins. That is idProof, about 36 declarations for 22756, and about 1,600 for the 26605+13263 union if it succeeds.
4. **Hard cases:**
   - 22756 alone first. It calibrates both cut time and the K peak.
   - Then 26605 and 13263 in one plan.
   - Each carries the limits from findings 7–10.

Rough total machine time: 4–6 h, run serially on the host.
