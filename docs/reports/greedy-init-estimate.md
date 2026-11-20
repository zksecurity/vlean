# Estimate: proving `Init` with greedy DAG packing

Date: 2026-11-20. Machine: 16 cores, 30.6 GiB RAM, no swap. This is an **estimate**. Nothing was proved, and no cargo command was run.
Each figure is labelled with its source:

- **measured**: copied from an existing record, which is cited;
- **simulated**: computed here from the saved scan records;
- **inferred**: produced by the time model or by reasoning.

Machine-readable companion: `docs/reports/greedy-init-estimate.json`.
Scripts and intermediate data: `docs/reports/greedy-init-estimate/`.

## Headline

Strict mode, saved scan records (the 15 records of `baseline-init-first35/cov.sh`), one job at a time as the pipeline runs today.
A point value is the mid scenario. A range runs from the low to the high scenario.

| Budget (batch row cap) | Batches | Declarations proved | Sequential wall time | With parallel jobs (≤ 30 GB) | Status |
|---|---:|---:|---|---|---|
| 135,000 rows, 10,240 MiB | 538 | 32,515 | **13.9 h** (12.7–16.3) | 9.6 h (7.8–13.3) | feasible, inside the measured envelope |
| 250,000 rows, 10,240 MiB | 300 | 32,736 | **8.9 h** (7.7–11.4) | 6.2 h (4.8–9.3) | feasible, at the edge of the measured envelope |
| 10,240 MiB only (607,207 rows) | 124 | 32,736 | **5.1 h** (4.0–7.8) | 3.5 h (2.5–6.6) | **conditional** on K memory (see Limits) |
| 16,384 MiB (942,726 rows) | 80 | 32,736 | 4.1 h (3.0–6.9) | 2.9 h (1.9–5.9) | **dropped**: K memory beyond any measured success |
| 22,528 MiB (1,233,926 rows) | 63 | 32,997 | 3.8 h (2.7–6.7) | 2.7 h (1.7–5.7) | **dropped**: needs an exclusive host, and memory is beyond any measurement |

For comparison, the current grouping needs 1,471 batches at 135,000 rows, documented at 43.5 h and projected at 37.5–46.1 h by the baseline.
Greedy packing alone reduces that to about 14 h. Moving to the memory-limited budget reduces it to about 5 h.
Almost all of the gain comes from letting inductive blocks share batches with plain declarations.
The baseline's consecutive "inductives packed" reconstruction already gave 570 and 125 batches. The DAG freedom of the greedy rule saves a further 6 % and 1 %.

All budgets cover about 32.5–33.0 k of the 59,979 declarations. Coverage is limited by stale failures in the saved records, not by the budget:

- most of the 15–17 k declarations behind a failed ancestor depend on a `Quot` admission that the saved records mark uncovered and that the current circuit supports;
- 4–6 k declarations depend on too-large units.

On a partial S1 rescan (sensitivity only, section 8) strict coverage rises to 37.0–38.4 k. With too-large units taken as premises it would be about 54.5 k.

## 1. Inputs and method

- **Units and edges (saved, simulated).** `baseline-init-first35/analysis/units.json` holds the 58,547 admission units of the pinned export in export order. For each unit it gives the declaration count, block or plain kind, scan rule rows, outcome class, scan wall seconds and the referenced constants. The referenced constants are the stand-in for the importer's syntactic edges. The baseline's reconstruction with these inputs reproduces the documented estimates exactly (1,471 / 32,515 at 135,000 rows; 2,769 / 28,449 at 30,000 rows). `units_extra.py` adds which scan caps produced each resource-limit record.
- **Greedy packing (simulated)** in `greedy.py` follows the brief's rule exactly:
  - Strict exclusion first: a failed outcome class, or rows above the cap R, excludes the unit and, transitively, every unit that depends on it.
  - A unit is ready when every dependency is in an earlier batch or in the current batch.
  - The next unit is the first ready unit that fits, in the order (depends on the current batch, then export order). A smaller unit is taken instead of closing the batch.
  - A batch closes only when no ready unit fits. Blocks and plain declarations mix freely.
- **Row cap.** R = min(row budget, the largest r with `Budget::mib(r)` ≤ memory). `Budget::mib` (`crates/vlean-plan/src/select.rs:21–33`) is 1,700 + min(⌈0.0041 r⌉, 1,800) + ⌈0.0111 r⌉ + ⌈0.010·max(0, r − 700,826)⌉ MiB. At 10,240 MiB this gives R = 607,207.
- **Batch rows** are the sums of scan rows over the batch's units. Replay shares rows inside a batch (run 1 replayed 6,629 rows against 6,937 summed), so these sums are an upper bound.
- **Imports** are the distinct referenced constants outside the batch. A dependency inside the batch is not an import. Implicit replay imports are not modelled; run 1 had 53 actual imports against 43 syntactic ones.
- **Path lengths** are computed exactly: the depth of each imported leaf in the canonical before tree (batches 0..i−1, then the leaf inside its batch). From these the simulation computes the link's compression requests and Poseidon2 height.
- **Join tree.** Canonical split over the batch roots, with unary lifts wherever the two child layers differ (the rule of section 7.8). The simulation reproduces run 1's 12 J0, 12 J and 2 lifts for 25 batches.
- **Sanity check (inferred).** Greedy packing puts the baseline's 35-unit prefix (70 declarations) into **one** batch. At run 1's per-job costs that is about 1.5 min against the 31.9 min measured.

## 2. Packing results (simulated, saved records, strict)

| | 135k rows | 250k rows | 10 GiB (607,207) | 16 GiB (942,726) | 22 GiB (1,233,926) |
|---|---:|---:|---:|---:|---:|
| Batches | 538 | 300 | 124 | 80 | 63 |
| Rows in batches, total | 72.6 M | 74.8 M | 74.8 M | 74.8 M | 76.8 M |
| Rows per batch, median | 134,996 | 249,996 | 607,205 | 942,724 | 1,233,924 |
| Smallest batch (the last) | 115,002 | 20,646 | 80,188 | 291,200 | 314,405 |
| Declarations (= exports) per batch, p10 / p50 / p90 / max | 26 / 53 / 98 / 342 | 51 / 98 / 182 / 524 | 126 / 236 / 372 / 1,494 | 205 / 365 / 636 / 1,793 | 288 / 467 / 796 / 2,063 |
| Batches mixing blocks and plain declarations | 201 | 145 | 84 | 61 | 54 |
| Imports, total | 98,356 | 75,976 | 52,307 | 43,515 | 40,178 |
| Imports per batch, p10 / p50 / p90 / max | 96 / 170 / 297 / 435 | 123 / 232 / 434 / 529 | 220 / 398 / 706 / 877 | 286 / 528 / 904 / 1,055 | 346 / 587 / 1,122 / 1,204 |
| Link path rows, max per batch | 6,992 | 8,950 | 14,296 | 17,475 | 19,083 |
| Link compression requests, max | 15,492 | 20,066 | 32,710 | 40,888 | 44,838 |
| Joins: binary J0 / binary J / lifts | 269 / 268 / 1 | 150 / 149 / 0 | 62 / 61 / 0 | 40 / 39 / 0 | 31 / 31 / 1 |

Every batch except the last fills at least 90 % of R, so the greedy rule packs tightly. All 571 inductive blocks are placed. The full per-batch lists are in `greedy-init-estimate/greedy.json`.

## 3. Too-large declarations and strict losses (simulated)

Excluded declarations by reason, out of 59,979:

| Reason | 135k | 250k | 10 GiB | 16 GiB | 22 GiB |
|---|---:|---:|---:|---:|---:|
| **over budget** (class `ok`, rows > R) | 455 (rows ≥ 135,422) | 304 (≥ 252,882) | 101 (608,284–1,045,000) | 16 (≥ 944,809) | 0 |
| **resource-limit** (scan cap reached, size unknown) | 5,549 | 5,549 | 5,549 | 5,549 | 5,549 |
| uncovered / recorder-defect / not-attempted | 148 / 27 / 1 | same | same | same | same |
| dependency, some ancestor failed (a plain failure) | 15,110 | 16,008 | 16,975 | 17,197 | 17,218 |
| **dependency, only too-large ancestors** | **6,174** | **5,206** | **4,442** | **4,305** | **4,039** |
| Covered | 32,515 | 32,736 | 32,736 | 32,736 | 32,997 |

The 5,549 resource-limit declarations (one unit each) are not uniformly "too large":

- **384 hit the raised caps** (1,048,576 live rows: 186; 120 s: 195; 4 GiB private memory: 3). They are too large for every budget here.
- **5,165 hit only the default caps** (32,768 live rows: 4,705; 12 s: 455; 768 MiB: 5) and were never retried. In the raised-cap retries that were run, 70–80 % of such units succeeded (682 of 967, and 161 of 200 in the step 9 sample). Their row quartiles were 76,525 / 177,880 / 391,362 / 444,282 (`DESIGN.md` 11.17). Many of them would fit the 250k and 607k budgets.

So "too large" means the two bold rows of the table. The losses in strict mode beyond them are the "only too-large ancestors" row.
One unit dominates the size cascade: `Int.add_mul_ediv_right` (unit 1133, 977,107 rows) has 18,320 transitive dependents. Only the 22 GiB budget admits it, and most of its dependents are also blocked by the Quot failure.

**Secondary: too-large units taken as premises** (assume mode for size only, strict for failures), simulated:

| | 135k | 250k | 10 GiB | 16 GiB | 22 GiB |
|---|---:|---:|---:|---:|---:|
| Covered | 38,689 | 37,942 | 37,178 | 37,041 | 37,036 |
| Premises | 6,004 | 5,853 | 5,650 | 5,565 | 5,549 |
| Batches | 750 | 395 | 156 | 100 | 77 |

**The dominant loss is stale.** Six of the 148 "uncovered" units are `Quot`, `Quot.mk`, `Quot.lift`, `Quot.liftOn`, `Quot.sound` and `funext`, from scans that predate quotient support. Each has about 24,800 transitive dependents.
The current circuit admits them (`DESIGN.md` 11.19), and the partial S1 rescan records all six as `ok`. That is why the "some ancestor failed" row is so large here and nearly vanishes in section 8.

## 4. Time model

### 4.1 Measurements used

| Source | Conditions | Figure |
|---|---|---|
| Run 1, `baseline-init-first35/report.md` (`analysis/run1-stats.json`) | 16 Rayon threads, idle, batches of 11–720 rows | certificate 15.62 s, K 19.65 s, L 17.71 s, binary J0 28.5 s, binary J 16.6 s, lifts L→J0 19.2 s and J0→J 14.3 s, final 5.6 s, planning 17.1 s |
| `DESIGN.md` 10.6, `link-fit-init.json` | single units, 8 threads, load 12–41 | K setup 2.9 / 4.4 / 5.5 / 12.1 / 13.6 s and prove 53.1 / 62.2 / 43.8 / 56.0 / 56.6 s at 83,645 / 146,490 / 308,925 / 437,979 / 700,826 rows. Padded cells 24.2 / 31.0 / 45.5 / 92.3 / 93.8 M. Peaks 2.3–8.2 GiB. 934,613 rows (134.3 M cells) and 978,468 rows (195.6 M cells) were OOM-killed at 14 GiB |
| `DESIGN.md` 10.6, rebased unit 4650 | – | 158,759 rows give 58.2 M cells (367 cells per row) |
| `DESIGN.md` 10.4 | 8 threads, load 8.5–10.6 | tiny K (0.9 M and 7.0 M cells) proved in 34.5 and 35.6 s |
| `DESIGN.md` 10.14, B3 PhaseA | 8 threads | K 141.3 s for 4 tiny jobs = 35.3 s per job. Against run 1's 19.65 s this gives the 0.556 conversion from 8-thread to 16-thread idle conditions |
| `DESIGN.md` 10.6 and 10.12 links | 8 threads | 303 imports, 6,060 path rows: 29.07 s, 44.2 M cells, Poseidon2 38.5 k requests in 65,536 rows. 51 imports: 26.5–30.1 s, 30.1 M cells, Poseidon2 29,240 in 32,768. Link cells stay at about 34 M for K proofs of 2–6 stacked columns. Poseidon2 has 301 columns (`b1-link.json`) |
| `DESIGN.md` 10.13 joins | – | J0 over two links 28.585 s; final-query AIR 295,448 / 524,288 rows, fixed by the WHIR parameters; initial openings 11,328 / 16,384 rows |
| Scan records | 16 concurrent workers | wall seconds per unit, 2,479–2,660 s summed over the covered units |

### 4.2 Model (inferred)

Per batch with r rows, w scan seconds, link Poseidon2 height p2 (padded) and K stacked columns kc:

- **Certificate** = 15.62 + f·w. The job reloads the 348 MB export and then emits and replays the batch (`pipeline.rs:248–256`).
- **Planning** = 17.1 + f·Σw. `select.rs` emits and reference-checks every batch's certificate serially in one process before the plan exists.
- **K** = 19.65 + s·r + k·(cells − 1 M), with cells = c·r. The fixed part includes K key generation in every job (`pipeline.rs:258–261`, `k.keygen`).
- **L** = 17.71·(cells_L / 30.1 M)^α + kw·max(0, kc − 6). Here cells_L = 30.1 M + 301·(p2 − 32,768) + 45·pow2(path rows), and p2 = pow2(27,000 + 2u + 2D + 4n + 4(n−1)). The formula is the link compression budget of 10.5 with the S1 export-leaf addition of 10.18.
- **Joins** use run 1's per-kind times. J0 and the L→J0 lift are scaled by the mean link cell factor to the power β, because J0's opening work follows the child's stacked width.

| Parameter | low | mid | high | Basis |
|---|---:|---:|---:|---|
| f (share of scan seconds re-spent) | 0.5 | 0.75 | 1.0 | Scan seconds were measured under 16-way contention |
| s (K setup, s per row) | 1.0e-5 | 1.5e-5 | 2.0e-5 | 10.6 setup: about 1.9e-5 s per row at 8 threads |
| k (K prove, s per M cells) | 0.12 | 0.20 | 0.35 | (56.6 − 35) s / 90 M cells × 0.556 ≈ 0.13. The two noisier units give more |
| c (padded cells per rule row of a packed batch) | 140 | 200 | 370 | 134–289 on 10.6 single units; 367 on the rebased unit 4650 |
| α, β, kw | 0.5, 0, 0 | 0.75, 0.25, 0.75 s | 1.0, 0.5, 1.5 s | Link time is flat between 30 and 44 M cells under load. The K-width effect is unmeasured |

Check against the five 10.6 units, using their measured cells (`timemodel.json`, `calibration`): the model gives 23–66 s, against 27–39 s for the measured times converted to run-1 conditions. The low and mid scenarios bracket the conversion; the high scenario is deliberately pessimistic.

**Extrapolation:**

- K was measured for single units up to 94 M cells and never for a multi-unit batch above 720 rows. The model reaches 85–225 M cells at 607k rows and 132–457 M cells at the dropped budgets.
- Links were measured with up to 303 imports and one export. Here batches have up to 435–877 imports and up to 342–1,494 exports at the kept budgets.

### 4.3 Stage totals, sequential (inferred, seconds)

| Budget | Planning | Certificates | K | L | Joins | Total h (low / mid / high) |
|---|---:|---:|---:|---:|---:|---|
| 135k | 1,877 | 10,263 | 14,457 | 10,800 | 12,461 | 12.7 / **13.9** / 16.3 |
| 250k | 1,948 | 6,617 | 9,947 | 6,351 | 7,012 | 7.7 / **8.9** / 11.4 |
| 10 GiB | 1,948 | 3,868 | 6,524 | 2,910 | 2,912 | 4.0 / **5.1** / 7.8 |
| 16 GiB (dropped) | 1,948 | 3,180 | 5,668 | 2,156 | 1,883 | 3.0 / 4.1 / 6.9 |
| 22 GiB (dropped) | 2,012 | 2,979 | 5,450 | 1,865 | 1,499 | 2.7 / 3.8 / 6.7 |

The stage figures are mid-scenario values.

At 135k rows the cost is still mostly fixed per batch: 538 × (15.6 + 19.7 + 17.7) s plus about 537 joins at 22.6 s = 11.3 h of the 13.9 h.
At 10 GiB, per-batch overheads fall to about 2.6 h. The size-dependent K term (mid about 1.1 h, high 3.1 h) and the serial replay in planning and certificates (about 1.0 h) become visible.

## 5. Limits a large batch could hit

1. **K memory against padded cells (binding, unsettled).** On the five completed K proofs, peaks follow roughly 0.55 + 0.082 GiB per M padded cells (2.3–8.2 GiB at 24–94 M cells). Both larger proofs (134 M and 196 M cells) failed at 14 GiB, above that line. Section 10.6 budgets 20–22 GiB for them on an exclusive host. The planner's `Budget::mib` sees rows only, and padded cells per row vary 134–367 in the data.
   - 135k rows: at most 19–50 M cells (≤ 4.6 GiB on the line). Safe.
   - 250k rows: 35–93 M cells (3.4–8.1 GiB). Within measured successes.
   - **607,207 rows: 85–225 M cells.** The batch fits 10 GiB only if c ≲ 170 cells per row. The mid scenario predicts 10.5 GiB on the line, which is a lower bound. A packed batch with c ≈ 370 would match the 14 GiB failures. The pipeline has no OOM retry (the job runner in `pipeline.rs`, about line 400, aborts on a failed job), so one such batch stops the run and forces a replan.
   - **16 GiB and 22 GiB: dropped.** Their batches would have 132–349 M and 173–457 M cells. Even the low end equals the unit that already failed at 14 GiB, and no proof above 94 M cells has succeeded. 22 GiB also exceeds the roughly 18 GiB available next to the current residents (run 1: 18.0 GiB available at start), so it needs an exclusive host. 16 GiB leaves room for nothing else. The planner itself allows both, because both are below MemTotal (`select.rs:34–49`).
2. **Trace-height bounds for the link's verification of K (not binding).**
   - The link key accepts a K proof when the sum over AIRs of interactions × max(height, 2^l_skip) is below p ≈ 2.0·10⁹ (10.2), with each AIR at most 2^24 rows under app(24).
   - The measured 978,468-row unit used 6.3·10⁷ (3 % of p), with its tallest AIR at 2^18 (`link-fit-init.json`). Scaled by cells, even the high scenario at 22 GiB uses about 7 % of p.
   - K stacked width (≤ 2,048 allowed) is 6–14 columns at 10 GiB and up to 28 columns at 22 GiB.
   - **Unsettled:** how the link's verifier work grows with K's stacked width beyond the 6 columns measured (modelled by kw).
3. **Link limits for many imports and exports (fits, extrapolated).**
   - The largest link in the simulation requests 44,838 compressions. With about 27 k from verifier work, Poseidon2 pads to 65,536 rows at the three kept budgets and to 131,072 at 16 and 22 GiB, against the leaf bound of 2^21.
   - Path AIR at most 19,083 rows (at most 2^15), import AIR at most 1,205 rows, export leaves at most 2,063.
   - Each opening is at most 19 levels (the before-tree depth plus the in-batch depth) against the 256 cap. Exports are far below the 24-bit count.
   - The column budget is fixed by the key and does not depend on the batch: 1,991 of 2,000 with S1.
   - **Unsettled:** time and memory of a link with about 400–900 imports and hundreds of exports, beyond the 303-import, 1-export measurement.
4. **Join fit at the internal preset (fits; lifts as in the tree).**
   - J0's final-query AIR is fixed at 295,448 of 524,288 rows by the WHIR parameters, independent of batch size.
   - J0's initial openings (11,328 of 16,384) and Poseidon2 (44,066 of 65,536) scale with the child links' stacked widths. A link whose Poseidon2 doubles to 131,072 rows gains about 19.7 M cells, about 9 stacked columns at 2^21. That doubles those two J0 tables at most, to at most 2^17, still below the 2^19 ceiling.
   - J0's own stacked width (97 + 1 of 512) has room.
   - No extra lifts are needed beyond the layer-equalising lifts counted above (0–1 per plan).
   - **Unsettled until measured:** the exact J0 heights over two cap-size links. They are expected below the ceiling.
5. **Not modelled.** Replay may split a batch when an implicit import lands in a later batch (a cycle split), adding batches. Run 1 had none. Implicit imports add about 23 % to the import count (run 1) and only matter to the link.

## 6. Sequential and parallel

- **Today (one job at a time).** The headline sequential column.
- **Parallel (inferred).** Certificates, K and L of different batches are independent once the plan exists (`pipeline.rs`). A join needs only its two children.
  - Certificate jobs use about 1.2 cores and 0.5 GiB, so they can overlap with proofs almost entirely.
  - Proof jobs used 76–80 % of the 16 cores in run 1, so a second concurrent proof job can recover at most the idle share: about 1.15–1.3× on proof work.
  - Planning stays serial.
  - Taking the range from "overlap certificates only" to "ideal CPU fill" gives 7.8–13.3 h at 135k, 4.8–9.3 h at 250k and 2.5–6.6 h at 10 GiB.
- **Memory headroom.** About 18 GiB is available with the current residents.
  - At 135k and 250k, two K jobs (≤ 4.6 / ≤ 8.1 GiB) fit together with certificates.
  - At 10 GiB, the 10 GiB K scope allows only one K job, plus one L or J job (≤ 4.5 GiB) and certificates. Two concurrent K jobs would need an exclusive host.
  - Any of this needs a scheduler change. The pipeline runs all certificates, then all K jobs, then all links, then the joins.
- **Further saving (code change).** Planning and certificate jobs replay every batch twice, together 0.7–1.4 h serially, and the export is loaded once per certificate job. Reusing the plan's certificates would remove one of the two replays.

## 7. S1 hashes

Under S1 a block opening costs m − 1 more compressions per distinct opening, plus m + 1 prefix rows (10.18). The measured figure is not yet in `DESIGN.md`.
An uncommitted run under `target/s1/fit/` reports 2 distinct openings with 4 prefix rows in a 5,748-row certificate (unit 1383), and none in unit 25900. That is below 0.1 % of rows.
Each export leaf adds two link compressions, which the link model includes. **Neither matters for the estimate.**

## 8. Sensitivity: the partial S1 rescan (inferred)

Another worker is rescanning `Init` at default caps (`target/s1/init-full/units.ndjson`). `overlay.py` read its first 24,216 records (sha256 `6e5a3c2f…cbc7`).
S1 `ok` records replace the saved ones. An S1 cap never replaces a saved `ok`, following the planner's merge rule. Results:

| | 135k | 250k | 10 GiB | 16 GiB | 22 GiB |
|---|---:|---:|---:|---:|---:|
| Batches | 593 | 338 | 151 | 98 | 225 |
| Covered (strict) | 37,003 | 37,432 | 38,407 | 38,407 | 40,134 |
| Covered with size premises | 54,430 | 54,569 | 54,757 | 54,842 | 54,858 |
| Sequential h, low / mid / high | 14.1 / 15.3 / 18.1 | 8.7 / 10.0 / 12.8 | 4.9 / 6.2 / 9.6 | 3.7 / 5.1 / 8.5 | 11.9 / 17.2 / 28.7 |

- The Quot repair adds about 4.5–5.7 k proved declarations at the kept budgets and roughly 10–25 % more batches and time. After it, the strict losses are almost all size-related: 14.7–17.4 k declarations behind too-large or capped ancestors.
- The 22 GiB row admits `Int.add_mul_ediv_right` and its large dependents, which roughly triples the rows.
- The S1 recorder also emits fewer rows where both scans succeed. Rescanned rows divided by saved rows: 0.90 below 1 k rows, 0.77 for 1–5 k, 0.57 for 5–20 k, 0.40 for 20–60 k and 0.13 above 60 k. The last two bands are biased, because only units that shrank below the default caps appear.
- So the final batch counts at the kept budgets may be lower than simulated here, and coverage higher, once the rescan finishes with raised-cap retries.

## 9. Calibration measurements that would tighten the estimate most

1. **Prove one greedy-packed batch at the 10 GiB cap end to end**, then J0 over two such links, on an idle host with 16 Rayon threads using the pipeline worker.
   - Target batch: about 607 k summed rows, mixed blocks and plain declarations, about 250 exports and about 400 imports.
   - Record per-AIR padded heights, total padded cells and stacked width, the K scope peak, and the K, L and J0 job times.
   - This settles c (the K time spread of 36–110 s per batch and the memory spread of 7.5–19 GiB), the K-width effect on the link, the link at hundreds of imports and exports, and the J0 heights.
   - If K exceeds 10 GiB, repeat at 250 k rows. That decides between the 5 h and the 9 h plan.
2. **Finish the S1 Init rescan, including a raised-cap retry of all capped units** (1,048,576 rows and 120 s, as in 11.15). Batch rows, the Quot repair and the 5,165 default-capped units determine batch count and strict coverage more than any time coefficient does. The partial data already move coverage by about 5 k declarations.

## Files

`docs/reports/greedy-init-estimate/`:

- `units_extra.py` → `units_extra.json`: scan caps of the resource-limit records.
- `greedy.py` → `greedy.json`: the packing for every budget, with per-batch rows, declarations, imports, path rows and link compressions, plus the size-premise variant.
- `overlay.py` → `overlay.json`: the S1 sensitivity run.
- `timemodel.py` → `timemodel.json`: the three scenarios and the calibration check.
- `summary.py` → `../greedy-init-estimate.json`.

To reproduce, run from the repository root: `python3 docs/reports/greedy-init-estimate/{units_extra,greedy,overlay,timemodel,summary}.py`, in that order (about 20 s in total). The scripts need the saved coverage records under `target/` and, for the overlay, the S1 file's first 24,216 records.
