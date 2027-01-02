# Baseline: strict proving of an `Init` prefix (run 1)

The [results](report.json) and logs use the original path `target/baseline/`.
The archive omits the executables and intermediate proofs.

Date: 2026-11-20 (UTC). Executables: `target/baseline/bin/` at commit `0d9fcbaf1353ea83f5d83545cdebd38b87c22aa9`
(`vlean-plan` sha256 `fae938ef…11e1`, `vlean-verify` sha256 `bae37534…ca63`). Export:
`target/c3-native-init.ndjson` (sha256 `93b61a43…30ba`, the same as in `docs/reports/b4-plan-init.json`). The 15 coverage
inputs match the hashes recorded there. Machine: 16 cores, 30.6 GiB RAM, no swap.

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

## Selection

The strict 35-unit prefix was the closest to the 45-minute target. Replay added
ten implicit imports to the 43 in the estimate and produced the same after root.

**Batches.** 15 batches are complete inductive families (3–4 declarations each). 10 batches hold 1–3 simple declarations.
Replayed rule rows per batch range from 11 to 699, with 6,629 in total. See the [batch list](run/plan.json).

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

## Verification

The prefix contains no theorems. In the [verification results](verify/results.json),
a corrupted root failed the root check. The other cases reached the theorem lookup,
so the verifier accepted the transition from the empty root. No consumer checked
an individual declaration's membership. See the [theorem-bearing run](../greedy-init-s2/report.md#theorem-bearing-strict-run)
for a successful opening.

### Fixed cost per batch (from run 1)

Batches had 11–699 rows, and job time did not depend on rows in that range. Measured job means:

- Certificate: 15.6 s. This is mostly loading the 348 MB export in one thread; the replay itself took milliseconds per unit in the scans.
- K: 19.7 s, including key generation and process start.
- L: 17.7 s.
- Joins: binary J0 28.5 s, binary J 16.6 s, lifts 14–19 s.

A b-batch plan therefore costs at least about 15.6 + 19.7 + 17.7 = 53 s per batch, plus about 22.6 s per join (b − 1 binary joins plus lifts).
That is about 76 s per batch before any row-dependent cost.
