# Baseline: strict proving of an `Init` prefix (run 1)


Note added by the coordinator on 2026-11-20: the files of this run were moved from `target/baseline/` to this directory and the paths below were rewritten accordingly. The frozen executables (`target/baseline/bin/`) and the 76 intermediate kernel, link and join proofs (`target/baseline/run/{kernel,links,joins}/`, 37 MB) were not committed. The run was produced at the working directory `target/baseline/`, so the logs and saved commands still show the original paths.
Date: 2026-11-20 (UTC). Executables: `target/baseline/bin/` at commit `0d9fcbaf1353ea83f5d83545cdebd38b87c22aa9`
(`vlean-plan` sha256 `fae938ef…11e1`, `vlean-verify` sha256 `bae37534…ca63`). Export:
`target/c3-native-init.ndjson` (sha256 `93b61a43…30ba`, the same as in `docs/reports/b4-plan-init.json`). The 15 coverage
inputs match the hashes recorded there. Machine: 16 cores, 30.6 GiB RAM, no swap.
Machine-readable companion: `docs/reports/baseline-init-first35/report.json`.

## Headline (measured)

| | |
|---|---|
| Selection | `--first 35`, strict, `--rows 135000`, default K budget 10,240 MiB |
| Statement | E → R, R = `[1810148434,130577714,2004877387,524687448,592698039,314989983,992337163,1593230829]`, no premises |
| Declarations proved | 70 (export units 0–34, from `Subtype` to `instPowNat`) |
| Batches / K / L / joins | 25 / 25 / 25 / 26 (12 binary J0, 12 binary J, 2 unary lifts), plus the final publication step |
| Pipeline wall time | **1,913.6 s = 31.9 min** (estimate: 44.4 min of proving, not counting certificate jobs) |
| Planning | 17.1 s, 658 MiB peak RSS. Each estimate run took about 14 s. |
| Peak memory | 4.05 GiB scope peak (binary J0). Minimum host MemAvailable during the run was 14.3 GiB. |
| Verification | Final proof root authenticated E → R unconditionally (inferred from where the verifier failed; see below). **No theorem check was possible.** |
| Failures | None in the pipeline: no retries, no batch splits, no cycle splits |

## Context and pre-run checks (measured)

- `pgrep -fa "cargo|vlean"` before the run showed no cargo and no vlean process. It listed only two Claude Code
  agent processes (the other worker's session and this one) and their wrappers. Other resident processes: rust-analyzer
  (1.7 GB RSS, idle), the VS Code server and the T3 server. Load average was 1.0.
- `df -h /root`: 14 GB available before the run. The minimum during the run was 13.0 GiB (13,676,552 KiB), well above the 4 GB stop line.
- `free`: 12.6 GiB used and 18.0 GiB available before the run (7.5 GiB shared).
- `RAYON_NUM_THREADS` was **not set**, so each worker used Rayon's default of 16 threads. The documented B3/B4 commands export 8.
  I left the pipeline's configuration as it is.

## How the selection was chosen

All estimates ran in strict mode with the 15 coverage records of `scripts/b3-plan-init.py`.
The full strict estimate at 135,000 rows reproduced the documented figures (1,471 batches, 32,515 covered, 156,470 s).
Sweep of `--first N` at 135,000 rows (estimated proving minutes, from the estimate's own sequential model):

| N | batches | covered | joins+lifts | est. min |
|---:|---:|---:|---:|---:|
| 25 | 17 | 52 | 16+2 | 30.3 |
| 30 | 22 | 63 | 21+1 | 38.9 |
| **35** | **25** | **70** | **24+2** | **44.4** |
| 38/40 | 27 | 75/77 | 26+1 | 47.8 |
| 50 | 29 | 89 | 28+2 | 51.5 |
| 100 | 39 | 156 | 38+1 | 69.1 |
| 200 | 64 | 283 | 63+0 | 113.2 |

At this prefix the row budget does not matter: `--first 40` gives 27 batches at both 30,000 and 135,000 rows,
because every batch is far below either budget. I chose N = 35 because its estimate is closest to 45 min. The estimate predicted 25 batches,
70 declarations, 43 imports and 2,666 s (0.74 h). The plan replayed to exactly 25 batches and 70 declarations, with 53 imports:
replay adds implicit imports that the syntactic estimate does not count. The estimate's after root equals the planned after root.

**Covered and excluded.** All 35 selected units (export units 0–34) are covered. None inside the prefix was excluded.
The other 59,909 of the 59,979 addressed declarations are excluded: 53,729 are "outside selection", and the rest carry their
scan reasons ("resource-limit" 5,549, "over budget" 455, "uncovered" 148, "recorder-defect" 27, "not-attempted" 1).

**Batches.** 15 batches are complete inductive families (3–4 declarations each). 10 batches hold 1–3 simple declarations.
Replayed rule rows per batch range from 11 to 699, with 6,629 in total. Every K estimate was 1,702–1,711 MiB. Batch list:
`docs/reports/baseline-init-first35/run/plan.json`, summarised in `report.json`.

## Commands

```sh
cd /root/vlean; B=docs/reports/baseline-init-first35; . $B/cov.sh   # COV = 15 x --coverage <scan>/units.ndjson
$B/bin/vlean-plan estimate target/c3-native-init.ndjson $B/est/s135k-first35 --strict --rows 135000 --chunk-rows 0 --first 35 $COV
systemd-run --scope -q -p MemoryMax=24G -p MemorySwapMax=0 /usr/bin/time -f "%e %M %U %S" \
  $B/bin/vlean-plan plan target/c3-native-init.ndjson $B/run --strict --rows 135000 --chunk-rows 0 --first 35 $COV
systemd-run --scope -q --unit=vlean-baseline-run -p MemoryMax=24G -p MemorySwapMax=0 /usr/bin/time -f "%e %M %U %S" \
  $B/bin/vlean-plan run target/c3-native-init.ndjson $B/run      # wrapper: $B/logs/run.sh
```

The outer scope (24 GiB, swap 0) bounds the planner process. The pipeline runs **each job in its own transient scope**:
10,240 MiB for certificate and K jobs and 10 GiB for link, join and final jobs, all swap-free. Those scopes are siblings, not
children, of the outer scope. Workers are started from `/proc/<pid>/exe` of the running frozen `vlean-plan`, so no path lookup is involved.
Logs: `logs/run.ndjson` (one timestamped JSON line per job), `logs/run.stderr` (empty), `logs/samples.txt`
(2 s samples of CPU busy %, MemAvailable, free disk and worker-scope memory), `logs/plan.*`, `logs/run.time`.

## Per-stage results (measured)

The pipeline is strictly sequential, one job at a time. Stage wall time ≈ sum of job seconds. Gaps between jobs total 9 s.

| Stage | Jobs | Stage wall s | Mean / min / max job s | Max scope peak | CPU busy (16 cores), mean / p90 | Estimate s |
|---|---:|---:|---|---:|---|---:|
| Planning + replay | 1 | 17.1 | – | 658 MiB RSS | 1 core | – |
| Certificates | 25 | 393.5 | 15.62 / 15.17 / 16.68 | 0.47 GiB | 7.5 % / 9 % (≈1.2 cores) | not modelled |
| K | 25 | 493.9 | 19.65 / 18.87 / 20.31 | 1.69 GiB | 77.5 % / 96 % | 1,358.5 (25 × 54.34) |
| L | 25 | 444.0 | 17.71 / 15.74 / 18.70 | 3.55 GiB | 75.9 % / 96 % | 750 (25 × 30) |
| Joins (J0, J, lifts) | 26 | 576.2 | 22.09 / 14.25 / 28.83 | 4.05 GiB | 80.3 % / 98 % | 557.8 |
| Final publication + check | 1 | 5.6 | 5.60 | 0.55 GiB | – | – |
| **Pipeline total** | 102 | **1,913.6** | | 4.05 GiB | 63.4 % mean ≈ 10.1 cores | 2,666.3 |

Join breakdown: binary J0 over two links 28.5 s mean (12 jobs, peak 4.05 GiB); binary J 16.6 s (12 jobs, peak 2.17 GiB);
lifts 19.2 s (L→J0) and 14.3 s (J0→J). These agree with the section 10.13 table (28.585, 16.745, 17.814 and 11.227 s).
Process accounting for the whole run: 18,832 s user and 370 s system CPU, about 10.0 cores on average.

**Estimate against actual.** Proving stages: 1,514 s measured against 2,666 s estimated (0.57×). K took 0.36× and L 0.59× of the model.
Joins took 1.03×. Certificate jobs (391 s, 20 % of the run) are not in the estimate. Including them, the whole run is 0.72× the estimate.
The model's K value of 54.34 s is the mean of 83k–700k-row single units. Here all batches have fewer than 700 rows.

**Throughput.** 70 declarations in 1,913.6 s is **131.7 declarations per hour** (130.5 per hour including planning).
Rule rows: 6,629 replayed rows / 491.2 s of K job time = **13.5 rows/s** for K alone, or 3.46 rows/s over the whole pipeline.
At this size the cost per batch is fixed: K time is flat between 11 and 699 rows (18.9–20.3 s).
Rows-per-second figures therefore say nothing about large batches.

**Sizes on disk** (bytes): certificates 25 files, 1,426,549 in total (3,030–152,922). K proofs 25 files, 12,426,538 (433,370–528,778).
Link proofs 25 files, 11,951,266 (465,426–481,730). Join proofs 26 files, 13,067,844 (311,034–614,938).
`final.proof` 333,946 (sha256 `3942f5e5…19d4`). `manifest.json` 15,753 (sha256 `24fddb0b…38d4`). `plan.json` 10,436,214.
Run directory 48 MB in total.

## Verification (measured)

**No theorem check was possible.** The 35-unit prefix contains no theorem. Its 70 declarations are inductive types,
constructors, recursors, definitions, instances and two `opaque` constants (`Void.nonemptyType`, `IO.RealWorld.nonemptyType`).
The kinds come from the export records: `logs/kinds.json`. `vlean-verify` opens only `thm` declarations:
`Export::theorem` in `crates/vlean-verify/src/export.rs` bails with "expected theorem" for anything else.
The coordinator decided not to run a second, theorem-bearing selection.

**Where the first theorems are.** The first is `Decidable.reflects_decide`, in strict batch 44, reached with `--first 112`.
The next four are `congrArg`, `noConfusion_of_Nat`, `Nat.zero_le` and `_private.Init.Prelude.0.noConfusion_of_Nat.aux`, all in batch 49.
That batch needs `--first 137`. `--first 140` gives 52 batches, 211 declarations and 6 theorems (the sixth is `Nat.le.brecOn`, batch 51).
From run 1's per-job times, that run would take about 65 min. These figures come from planning probes kept in `docs/reports/baseline-init-first35/probe/` (manifests only).

**What was verified instead.** All runs use `target/baseline/bin/vlean-verify target/c3-native-init.ndjson POLICY OPENING
docs/reports/baseline-init-first35/run/final.proof`, in the default unconditional mode. The opening comes from `vlean-plan opening docs/reports/baseline-init-first35/run/manifest.json B E`.
The policy holds root R, `"before": []` and `"allowed_axioms": []`. Each call took 19.4–20.1 s at a 1.28 GiB peak RSS.
Script: `verify/check.py`; policies, openings and outputs: `verify/`, `verify/results.json`.

| Case | Theorem in policy | Opening of | Exit | Message (stderr) |
|---|---|---|---:|---|
| early | `Subtype.mk` (constructor) | batch 0 entry 1 | 1 | `Error: expected theorem` (verify `export.rs:279`) |
| choice | `IO.RealWorld.nonemptyType` (opaque) | 8/1 | 1 | `Error: expected theorem` (`export.rs:281`) |
| middle | `Nat.le.refl` (constructor) | 15/1 | 1 | `Error: expected theorem` (`export.rs:279`) |
| late | `instPowNat` (definition) | 24/1 | 1 | `Error: expected theorem` (`export.rs:281`) |
| outside selection | `Iff.mp` (a theorem, not in the selection) | `Subtype.mk`'s opening | 1 | `Error: theorem address` (`vlean-verify/src/lib.rs:88`) |
| outside selection | `PProd.mk` | `instPowNat`'s opening | 1 | `Error: expected theorem` (`export.rs:279`) |
| wrong root | `Subtype.mk`, root limb 0 changed by +1 | 0/1 | 1 | `Error: before or after root` (`vlean-join/src/root.rs:239`) |

What these runs show:

- **The final proof's root check passed. This is inferred, not printed.** `verify_allow_assumptions` (`vlean-verify/src/lib.rs:231–246`) runs
  `vlean_join::verify_root` before `check_opening`. Root check means native STARK verification under locally generated keys, plus
  before = E and after = R.
  - With a corrupted root, the call fails inside `verify_root` with "before or after root".
  - With the correct root, all five other cases got past `verify_root` and failed only in the theorem lookup.
  - So `final.proof` authenticates E → R unconditionally. The CLI prints no success line for this, because it never reaches its output.
- **Outside the selection.** `Iff.mp` is a genuine `Init` theorem outside the selection. It was rejected with "theorem address": its
  recomputed address differs from the address in the only openings the manifest can supply. The manifest has no entry
  for `Iff.mp`, so the planner cannot produce an opening for it.
- **Not shown.** No path was folded to R for any declaration, because the opening step is never reached for a non-theorem.
  The membership of the 70 declarations under R therefore rests on two things: the planner's own recomputation (estimate and plan
  agree on R) and the proof chain's statement. No consumer-side opening checked it.

## Failures and retries

None in the pipeline: 102 jobs, all `created: true`, no retry, no batch split, no cycle split, empty stderr.
The only failures were the verifier refusals above, which the selection caused. No limit came close to being reached
(largest scope peak 4.05 GiB against a 10 GiB limit; disk above 13 GiB).

## Analysis (inference, not measurement)

Everything below comes from reading the code at `0d9fcba` and replaying the planner's grouping offline. No further proving was done.

### Why 25 batches for 35 units and 6,629 rows

`crates/vlean-plan/src/select.rs:563–567` opens a new group unless three conditions all hold: the unit is simple, the current group's first unit is simple,
and the summed rows still fit the budget. As a result:

- Every inductive family is a batch of its own.
- Consecutive simple units pack together only between two inductive families.

`Source::emit` (`select.rs:180–215`) enforces the same rule at certificate time. A multi-unit batch accepts only `Declaration::Simple`
and fails otherwise with "inductive unit needs a separate batch". The certificate layer itself would allow more:
`vlean_trace::certificate::emit_selected` (`crates/vlean-trace/src/certificate.rs:1109–1173`) records whole inductive blocks
(`record_inductive`) inside a multi-declaration `Batch`. The planner does not use that path.

The start of `Init` alternates between inductive families (`Subtype`, `Nonempty`, `Inhabited`, `PUnit`, `EST.Out`, `Option`,
`List`, `Array`, `Nat`, `LT`, `Nat.le`, `Fin`, `HPow`, `Pow`, `NatPow`) and short runs of 1–3 definitions that depend on them.
The result is 15 family batches and 10 simple batches, each a few hundred rows against a 135,000-row budget.

### Fixed cost per batch (from run 1)

Batches had 11–699 rows, and job time did not depend on rows in that range. Measured job means:

- Certificate: 15.6 s. This is mostly loading the 348 MB export in one thread; the replay itself took milliseconds per unit in the scans.
- K: 19.7 s, including key generation and process start.
- L: 17.7 s.
- Joins: binary J0 28.5 s, binary J 16.6 s, lifts 14–19 s.

A b-batch plan therefore costs at least about 15.6 + 19.7 + 17.7 = 53 s per batch, plus about 22.6 s per join (b − 1 binary joins plus lifts).
That is about 76 s per batch before any row-dependent cost.

### Distribution over the whole strict `Init` plan

The saved estimate gives only totals. I therefore re-implemented the strict grouping loop in Python (`analysis/reconstruct.py`, `analysis/simulate.py`).
The inputs are the export's direct constant references, which stand in for the importer's syntactic dependency edges, and the same 15 coverage records
with the same merge rule.

The reconstruction reproduces the documented estimates **exactly**: 2,769 batches and 28,449 covered at 30,000 rows; 1,471 and 32,515 at 135,000 rows,
with identical exclusion-reason counts. At 700,826 rows it gives 1,087 batches and 32,736 covered. The documented row says 1,074; that row predates the
B5 memory reserve, which now caps a batch at about 607,000 rows within 10,240 MiB.
It reproduces the 25-batch, 70-declaration prefix. Its 6,937 scan rows compare with 6,629 replayed, because replay shares rows within a batch.
It does not model replay splits or implicit imports.

For the 135,000-row strict plan (1,471 batches, 72.6 M scan rows):

| | value |
|---|---|
| Inductive-family batches | 571 (1,917 declarations) |
| Single-unit batches | 630 |
| Batches under 1,000 rows | 522 |
| Rows per batch, deciles | 223, 372, 637, 1,535, **8,127 (median)**, 44,243, 110,217, 128,424, 133,400 |
| Rows per batch, mean / max | 49,358 / 134,997 |
| Batches over 67,500 rows | 535, holding 65.3 M of the 72.6 M rows (90 %) |
| Declarations per batch, deciles | 3, 3, 3, 4, **7**, 17, 32, 48, 63 (mean 22.1, max 104) |

The distribution is bimodal. About half the batches look like run 1's: tiny family or definition batches whose cost is fixed.
About 535 batches are near the budget and hold 90 % of the rows. Run 1 measured only the first kind.

### Projected time for all of `Init` and with full packing

Model: sequential jobs, as in the pipeline.

- Certificate: 15.6 s plus the scan's replay wall seconds for the batch.
- K and L: the run 1 small-batch times, ramping linearly to large-unit values at 83,645 rows and flat beyond.
- Joins: run 1's per-kind times. These do not depend on K size.

The large-unit values define three scenarios:

| Scenario | K at ≥ 83,645 rows | L at ≥ 83,645 rows |
|---|---|---|
| low | 54.34 s (the 10.6 prove times) | stays at 17.7 s |
| mid | 54.34 s | 30 s |
| high | 54.34 + 19.7 s, adding run 1's whole small-job overhead on top | 30 + 17.7 s |

Calibrated on run 1, the model gives 0.53 h for `--first 35`, which is the measured value by construction.
The analysis files are `analysis/timemodel.py` and `analysis/timemodel.json`.

| Plan | Batches | Projected hours, low / mid / high | Documented estimate |
|---|---:|---|---:|
| strict 135,000, current grouping | 1,471 | 37.5 / 39.6 / 46.1 | 43.5 h |
| strict 30,000, current grouping | 2,769 | 64.4 / 66.5 / 72.8 | 81.8 h |
| strict 135,000, inductives packed with simple units | 570 | 18.1 / 20.1 / 25.9 | – |
| strict, inductives packed, up to the 10,240 MiB memory cap (≈ 607,000 rows) | 125 | 4.6 / 5.0 / 6.3 | (31.7 h at 700,826 rows, optimistic) |

What this implies for the documented 43.5 h:

- The figure is roughly right for the current grouping, probably in the 37–46 h range on this machine with 16 Rayon threads.
- Its parts are off in opposite directions:
  - It omits about 7 h of certificate jobs (1,471 × 15.6 s of export loading plus about 0.7 h of replay).
  - It overstates K for the roughly 520 tiny batches (54 s against a measured 20 s).
  - It overstates L when L is near 18 s.
- Joins are modelled correctly.
- Most of the remaining cost is per-batch overhead. Removing the inductive-only rule alone would cut the batch count by about 2.6×.
  Packing up to the memory budget would cut it by about 12×, to a projected 5–6 h.

Assumptions and caveats behind these projections:

1. Large-batch K and L times come from **single-unit** proofs in section 10.6. Their thread count and keygen accounting differ from this run, and K time
   depends on padded AIR heights, not on rows. No multi-unit batch near 135,000 rows has been proved, and no batch near 600,000 rows.
2. K memory for packed batches near 607,000 rows is unmeasured. The planner's estimate includes the B5 reserve, but section 10.15 states that
   multi-unit packing "has no measured upper bound". Single units at 934,613 and 978,468 rows failed at 14 GiB.
3. Packing inductives requires a planner change. `Source::emit` refuses mixed batches today. Whether K, the replay boundary and the anchors behave the same for mixed batches is untested.
   Replay may also split groups (cycle splits) and add implicit imports. Run 1 had 53 imports against 43 estimated.
4. Scan replay wall seconds stand in for certificate replay inside a batch.
5. These projections are sequential. Run 1 used about 10 of 16 cores on average, and the certificate stage used about 1.2.
   Running certificate jobs concurrently with proofs, or two proofs at once (peaks were at most 4.05 GiB here), could shorten wall time further. That is unmeasured.
6. A hash change is pending, so these proofs and roots will be superseded. Per-job costs may also shift.

## Files

- Report: `docs/reports/baseline-init-first35/report.md`, `docs/reports/baseline-init-first35/report.json`
- Final proof: `docs/reports/baseline-init-first35/run/final.proof`, manifest `docs/reports/baseline-init-first35/run/manifest.json`, plan `docs/reports/baseline-init-first35/run/plan.json`
- Artifacts: `docs/reports/baseline-init-first35/run/certificates/` and, not committed, `target/baseline/run/{kernel,links,joins}/`
- Logs: `docs/reports/baseline-init-first35/logs/`. Estimates: `docs/reports/baseline-init-first35/est/`. Planning probes (manifests): `docs/reports/baseline-init-first35/probe/`.
- Verification: `docs/reports/baseline-init-first35/verify/`. Analysis: `docs/reports/baseline-init-first35/analysis/`.
- `target/baseline/RUNNING` was deleted at about 10:58 UTC, after the pipeline and the verifier calls and before the analysis and the report.
  Nothing was committed, no cargo was invoked, and no source was edited.
