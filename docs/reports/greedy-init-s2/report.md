# S2. Greedy batches on Lean `Init`

The input is the 58,547-unit export with SHA-256 `93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`. The four v3 coverage files and their hashes are in the [S1 record](../s1-init-estimates.json). They comprise the full default-cap scan and S1's completed probes. S2 performed no raised-cap retries. The machine has 16 cores, 30.6 GiB RAM and no swap. Every S2 timing uses eight Rayon threads, one job at a time, with a 10 GiB cgroup limit and swap disabled. Stage peaks are cgroup charges. Planning peaks are maximum resident process sizes from GNU time. The historical baseline used 16 Rayon threads and the preceding key set.

## Capacity and measured fits

The [calibration](measurements.json) used the greedy planner at `b01219c`.
The first measurement applied the previous 10,240 MiB fit to a strict greedy plan with 1,200 eligible units. Batch 0 packed 646 units with 763 public exports and no imports. Its 607,201 summed scan rows replayed to 504,024 rule rows. The certificate worker took 23.96 s and peaked at 1.73 GiB. Kernel trace setup took 18.78 s. It produced 140,228,470 padded cells with maximum height 2¹⁸ and nine common stacked columns. The prover reached the 10 GiB cgroup limit and the scope reported `oom-kill` at 46.94 s. The expression store's arity-two table alone occupied 65,011,712 padded cells.

Repeating the same selection with a 250,000-row cap gave two adjacent mixed batches that proved through a direct binary J0. Peaks are GiB. Times are complete worker seconds, including local setup and verification.

| Quantity | Batch 0 | Batch 1 |
|---|---:|---:|
| Units / exports / imports | 439 / 548 / 0 | 142 / 148 / 192 |
| Summed singleton rows / replayed rules | 249,998 / 225,671 | 249,994 / 193,215 |
| K padded cells / maximum height / common stacked width | 71,516,816 / 2¹⁷ / 5 | 60,781,310 / 2¹⁷ / 4 |
| Certificate s / peak GiB | 18.61 / 1.01 | 18.45 / 0.92 |
| K s / peak GiB | 56.83 / 7.58 | 54.59 / 7.22 |
| L padded cells / maximum height | 50,737,407 / 2¹⁸ | 45,996,197 / 2¹⁸ |
| L s / peak GiB | 33.56 / 3.96 | 32.85 / 3.87 |

The binary J0 composed the links in 34.87 s at 3.66 GiB. Trace generation took 2.13 s and proving took 28.39 s. The largest table had 295,448 live final-query rows, padded to the 2¹⁹ ceiling. Stacked widths were 97 common and one cached. The weighted interaction count was 4,995,460. No preliminary lifts were needed. Full per-AIR padded heights, cells and local timings accompany the report in [measurements.json](measurements.json).

A separate assume-mode measurement exercised the link's import and export paths together. To reproduce its selection, take successful fresh scan records with at most 125 rule rows, skip indices divisible by five, and take the earliest unique display roots until their public blocks have 1,500 members. The resulting batch had 1,395 units, 64,701 rule rows, 1,500 exports, 1,120 imports and 13,120 import path rows (maximum depth 11). Certificate generation took 16.67 s at 0.63 GiB. K took 42.71 s at 2.70 GiB for 37,917,332 cells. L took 32.45 s at 3.88 GiB for 46,858,085 cells with maximum height 2¹⁸.

The final worker also replayed the saved oversized candidate through preflight. It rejected 140,228,470 padded cells at a projected 16,679 MiB, named the smaller-row continuation and published no proof.

## Same 35 units as the baseline

The selected unit indices and all 70 public names match the baseline, from `Subtype` through `instPowNat`. Sharing removed 400 recorded rules and all 53 external imports. The result contains one K, one L, and one unary J0 from the empty root. An explicit native empty-before root check succeeded. The [published proof](first35/final.proof), [manifest](first35/manifest.json), and [root check](first35/empty-root-check.json) identify the v3 statement. This prefix contains no theorem.

| Stage | Baseline seconds / peak GiB | Greedy seconds / peak GiB |
|---|---:|---:|
| Plan and replay, peak RSS | 17.1 / 0.64 | 17.07 / 0.58 |
| Certificates | 393.5 / 0.47 | 15.78 / 0.44 |
| K | 493.9 / 1.69 | 34.73 / 1.74 |
| L | 444.0 / 3.55 | 30.21 / 3.57 |
| Joins | 576.2 / 4.05 | 33.39 / 1.94 |
| Final publication and check | 5.6 / 0.55 | 10.14 / 0.55 |
| Cold pipeline including launches | 1,913.6 / 4.05 | 124.86 / 3.57 |
| Units / declarations / rule rows | 35 / 70 / 6,629 | 35 / 70 / 6,229 |
| Batches / jobs | 25 / 102 | 1 / 5 |

The elapsed pipeline time fell from 31.9 minutes to 2 minutes 4.86 seconds (15.3×). The old run used 16 Rayon threads and old keys. The new run used eight threads under v3. Counts and timings for the original run are in the [baseline report](../baseline-init-first35/report.md).

## Theorem-bearing strict run

The `--first 3450` selection produced 20 batches, 3,911 public declarations, 7,250 batch imports, 19 binary joins, and zero assumptions. The maximum import path was 15. Planning took 282.86 s at 1.92 GiB process RSS. The recorded cold run started with only the validated plan and manifest. Each certificate and proof was generated in the new artifact directory.

An earlier pilot exposed a CPU witness construction defect. In its second batch the standalone `lsub-param-hit` table received multiplicity nine on padding row 10. The request had an all-zero tuple with a live provider in a later table. The AIR requires padding multiplicity zero. The host now checks the valid flag before assigning a standalone provider its count. The two strict publications used the host witness fix in `c90e9df` for the theorem run and the earlier v3 emitter for the 35-unit run. The pair review later generalized the CPU gate check in `e403d54`. Both publications verify under the same four pin pairs. The pilot proved and verified batch 0 before stopping at batch 1 (`target/s2/theorems/run.log` and `run.err`). On retry, batch 1’s original 224,918-rule certificate proved and verified in 59.10 s at 7.49 GiB (`worker-kernel-1.log` in the same directory). Batches 2 through 19 passed local AIR constraint checks before the fresh timing run (`target/s2/checked-shapes.log` lists their certificates in order). A regression checks the standalone padding row and the later live provider. This fix preserves the kernel key.

| Stage | Jobs | Elapsed s | Largest scope GiB |
| --- | ---: | ---: | ---: |
| certificate | 20 | 395.37 | 1.06 |
| kernel | 20 | 1,154.43 | 7.59 |
| link | 20 | 712.07 | 3.99 |
| join | 19 | 756.99 | 3.69 |
| final | 1 | 10.34 | 0.55 |
| Cold pipeline | 80 | 3,046.04 | 7.59 |

The K, link and join workers took 43.72 minutes. The pipeline took 50.77 minutes. All 80 jobs created their artifact. The 20 K proofs used 4,084,892 rules in total and ranged from 20,211,020 to 72,020,686 padded cells. The final after root was `[1495995775, 1327111330, 1625131371, 1245605560, 1539886315, 933780368, 1494221919, 1019944281]`. The empty-before root was `[561177320, 1701734769, 482510733, 437877422, 1693049846, 1247740528, 1562677254, 433906340]`. The [final proof](theorems/final.proof) authenticates the [manifest](theorems/manifest.json).

| Native verifier request | Batch / member index | Leaf to root | Result |
| --- | ---: | --- | --- |
| [`Nat.add_assoc`](theorems/Nat.add_assoc.opening.json) | 2 / 77 | `RLRRLLRLLRLLL` | [unconditional, no axioms](theorems/Nat.add_assoc.result.json) |
| [`Array.ext`](theorems/Array.ext.opening.json) | 16 / 2 | `LRLLLLLLLLR` | [unconditional, no axioms](theorems/Array.ext.result.json) |
| [`Bool.and_assoc`](theorems/Bool.and_assoc.opening.json) | 19 / 0 | `LLLLLRRR` | [unconditional, no axioms](theorems/Bool.and_assoc.result.json) |
| [`Int.mul_add`](theorems/Int.mul_add.opening.json) | 2 / 77 | `RLRRLLRLLRLLL` | [rejected, theorem address](theorems/Int.mul_add.result.json) |

L and R give the side containing the current digest at each fold. Each linked opening includes all sibling digests. The outside request used the valid opening of `Nat.add_assoc`. The verifier rejected the requested theorem address.
