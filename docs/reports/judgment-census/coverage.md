# Cut census 2: coverage under judgment cuts at absolute proof budgets

Labels used throughout:
- **measured**: a count observed on a specific unit.
- **estimate**: a sample proportion scaled to its stratum, with a 95% Wilson interval and finite-population correction.
- **extrapolation**: a number carried to a population that was not sampled.

Code: HEAD `6643a3c`. There is no change to `crates/vlean-{trace,spike,import,coverage,refcheck,cert}` since `d26a534`. The coverage worker binary is `target/release/vlean-coverage` (built 2026-11-19 15:17), copied to `vlean-coverage.bin`; its sha256 is in `vlean-coverage.sha256`.

## Headline

Budget ladder: 131,072 / 262,144 / 524,288 rule rows per proof.

| Population | Coverage A+B (D counted as failing) | D counted as splitting | Units outside |
|---|---|---|---|
| All of Init (58,547 units) | **98.9% [98.3, 99.3]** at every budget | ≤100% [99.7, 100] | about 1.1% D, 0 C, 0 E |
| Mathlib shard 0/50 (14,443 units) | **99.2% [98.5, 99.5]** at every budget | 99.99% [99.7, 99.99] | about 0.8% D, 1 C (the inductive block `Bialgebra`), 0 E |
| All of Mathlib (extrapolation, ×50) | about 99.2% | about 99.99% | same shares as the shard |

These figures are for the raised caps alone (2,097,152 rows, 240 s), with κ = 1.5.

- **No emitted declaration failed to split under judgment cuts.** That holds in both populations, at every budget and under both cost conversions, with one exception: under the conservative conversion κ = 1.0 at 131,072 rows, three Mathlib theorems keep a root piece above the budget (see class C).
- The whole gap to 100% is **class D**: declarations whose certificate the recorder does not produce in time. It is not size. There are 23 class D units in the samples (14 Init, 9 Mathlib). For the 18 whose native check time was measured, the native kernel checks the declaration in **0.04 to 172 ms**.
- The deep retries (16,777,216 rows, 900 s) recovered 5 of the 13 D units that were retried. Every recovered unit fits or splits at every budget, at sizes up to 2.39M rule rows.
- The question is therefore at the owner's "near 99%". The remaining 1% is recorder search time, not splittability.

## Method

1. **Scan currency.**
   - *Mathlib.* The most recent shard is `target/review-resolution/mathlib` at `d26a534`, clean, default caps. It includes the quotient and String support, and no recorder code changed after it. I used it as is: 12,442 ok, 2,001 resource-limit, 0 uncovered, 0 defect.
   - *Init: the latest full scan is stale.* `coverage-benchmark-2/init` is at `331e1aa`, before recorder reuse and before quotient and String support. I did **not** rerun all of Init. Instead I used its classes as fixed strata:
     - **old-ok** (51,627 units). These are taken as A. Check: a fixed-seed sample of 1,000 was rerun at default caps and current code, and **1,000/1,000 were ok**. The 95% upper bound on the failure share in this stratum is 0.3%.
     - **old-uncovered/defect** (157). `target/review-resolution/classes` (`d1444785`, default caps, the current recorder plus tests) reran all 157: 151 ok, 6 capped. All 6 capped units entered my raised run, so this stratum is exact.
     - **old-capped** (6,763). A random sample of 150 was run at raised caps.
   - The old-capped stratum still contains units that now pass at default caps. They come out as class A, so the stratification stays unbiased.
2. **Raised-cap sample.**
   - Draws:
     - Init: 150 of 6,763 (seed 2026112001), plus the 6 exact units.
     - Mathlib: 150 of the 1,993 capped non-inductive units (seed 2026112002), plus all **8** capped inductive blocks.
     - Method: `random.Random(seed).sample(sorted(population), n)`.
   - Caps: **2,097,152 live rows, 240 s, 3,072 MiB** private per worker.
   - Workers: 3 for Init and 2 for Mathlib, each run in its own systemd scope (9 GiB and 16 GiB). The Mathlib loader is about 9.5 GB of shared memory.
3. **Cut analysis.**
   - The tool is the previous `cut-census`, changed to take **absolute** budgets (`CC_BUDGETS`) and to keep sweeping its threshold until the largest piece fits the smallest budget. Mode (iii) is dropped.
   - Every kept certificate of 12 MB or more was analysed and then deleted. A certificate under 12 MB has U < 92k, which is below every budget.
   - Certificate disk use never exceeded 1.4 GB. All 291 emitted certificates in the samples replayed `Ok` in the instrumented checker.
4. **Conversion from rule rows to the tool's cost unit.**
   - A budget of b rule rows becomes **κ·b cost units**. The cost of a piece is rows + store nodes + 2 × hashed boundary nodes, as before.
   - κ = 1.5 is the measured median of U/N on unsplit certificates:
     - 90 current-code Init certificates over 65k rows (`step9/raised200-*`): median 1.518, p10–p90 1.50–1.53.
     - In this sample: Init 1.518 (49 certificates), Mathlib 1.617 (p10–p90 1.51–1.74, 81 certificates).
   - **Sensitivity:** κ = 1.0 (budget in cost equals budget in rows; a conservative reading of the memory formula) is reported as well. A is decided on U ≤ κ·b. Counting A by rule rows instead changes only one Mathlib unit at 524,288.
5. **Deep retries of D.**
   - Caps: 16,777,216 rows, 900 s, 5 to 6 GiB, one or two at a time.
   - Init: 3768, 4213 and 17315. Then 3917, 3931, 19646 and 57851 as a second wave. The 3 to 4 seeded picks come from the first 6 D units seen (seed 2026112004), plus the only live-row cap.
   - Mathlib: all 3 private-memory units and the live-row unit, plus 2 of the 5 deadline units (seed 2026112005).
   - Native kernel check times come from `--native-only`: a fresh run for Init (`nat-init/`), and the existing all-Mathlib native run `coverage-benchmark-2/mathlib-native` (same kernel code).

## Classification tables

Format of each cell: sample (+ exact) → estimated share of all units [95% interval]. The raised caps alone are used, with κ = 1.5.

### All of Init (58,547 admission units; strata 51,778 known A, 6 exact, 150 of 6,763 sampled)

| Budget (rows) | A | B | C | D | E |
|---|---|---|---|---|---|
| 131,072 | 117+5 → 97.46% [96.63, 98.13] | 19+1 → 1.46% [0.96, 2.18] | 0 → 0% [0, 0.28] | 14 → 1.08% [0.66, 1.73] | 0 → 0% [0, 0.28] |
| 262,144 | 134+5 → 98.77% [98.09, 99.22] | 2+1 → 0.16% [0.04, 0.54] | 0 | 14 → 1.08% | 0 |
| 524,288 | 136+6 → 98.92% [98.27, 99.34] | 0 → 0% [0, 0.28] | 0 | 14 → 1.08% | 0 |

At every budget:
- Coverage A+B is 98.92% [98.27, 99.34] of all units, and 98.92% [98.31, 99.46] of the units not in E. They are the same because E is 0.
- Bounds: 98.92% if every D unit fails, and 100% [99.72, 100] if every D unit splits.
- In units: about 57,916 covered and about 631 [386, 1,013] in D.

### Mathlib shard 0/50 (14,443 admission units; 12,442 known A, 8 exact inductive blocks, 150 of 1,993 sampled)

| Budget (rows) | A | B | C | D | E |
|---|---|---|---|---|---|
| 131,072 | 97+7 → 95.12% [94.07, 96.08] | 44 → 4.05% [3.16, 5.07] | 0+1 → 0.01% | 9 → 0.83% [0.45, 1.49] | 0 → 0% [0, 0.32] |
| 262,144 | 117+7 → 96.96% [95.99, 97.74] | 24 → 2.21% [1.54, 3.09] | 0+1 → 0.01% | 9 → 0.83% | 0 |
| 524,288 | 131+8 → 98.25% [97.42, 98.84] | 10 → 0.92% [0.52, 1.60] | 0 | 9 → 0.83% | 0 |

- Coverage A+B is 99.17% [98.51, 99.54], and 99.17% [98.61, 99.63] of the units not in E.
- Bounds: 99.17% if D fails, and 99.99% [99.67, 99.99] if D splits.

### After the deep retries (same tables, with recovered D units reclassified)

Recovered units are moved from D into A or B. Measured (+ exact) counts at κ = 1.5:

- **Init:**
  - 131,072: A 118+5, B 20+1, D 12.
  - 262,144: A 135+5, B 3+1.
  - 524,288: A 137+6, B 1.
  - Coverage is **99.08% [98.45, 99.46]** at every budget; D is 0.92% [0.54, 1.55], and C and E are 0.
  - Recovered: 4213 and 19646 (2 of 7 retried).
- **Mathlib shard:**
  - 131,072: A 98+7, B 46, C 0+1, D 6.
  - 262,144: A 118+7, B 26, C 0+1.
  - 524,288: A 132+8, B 12.
  - Coverage is **99.44% [98.86, 99.73]**; D is 0.55% [0.26, 1.14].
  - Recovered: 137350, 332150 and 501700 (3 of 6 retried).
- **Caveat:** only 13 of the 23 D units were retried. These "after" figures are therefore a lower bound on what longer caps achieve, not an estimate of it. The 10 unretried D units stay in D.

### Sensitivity κ = 1.0 (budget in cost units equals budget in rows)

- **Init:** coverage is unchanged at every budget. B grows to 36 units at 131,072 (2.55%) and 12 units at 262,144.
- **Mathlib shard:**
  - At **131,072**, A is 92.71%, B 6.16% and C **0.30% [0.12, 0.78]**: 3 sampled theorems and 3 inductive blocks. Coverage is 98.88% [98.16, 99.33].
  - At 262,144 and 524,288, C is the single block `Bialgebra` and coverage is 99.17%.

### B in detail (κ = 1.5, raised caps; "aux" = mode (i) cuts on the theorem's own value alone also suffice)

| Population, budget | B | aux suffices | proofs median / max | total-work overhead median (range) |
|---|---:|---:|---|---|
| Init, 131,072 | 20 | 20 | 5 / 8 | 1.66 (1.06–2.01) |
| Init, 262,144 | 3 | 3 | 4 / 4 | 1.32 (1.14–1.40) |
| Mathlib, 131,072 | 44 | 16 | 6 / 86 | 1.39 (1.12–2.59) |
| Mathlib, 262,144 | 24 | 8 | 4 / 42 | 1.34 (1.09–1.68) |
| Mathlib, 524,288 | 10 | 3 | 5 / 21 | 1.30 (1.07–1.43) |

- In Init, auxiliary-lemma cuts alone give the same coverage as all five judgments. Every emitted Init unit over budget is a theorem whose value spine splits.
- In Mathlib, auxiliary-lemma cuts alone give 96.6% [95.6, 97.4] at 131,072, 97.7% [96.8, 98.4] at 262,144 and 98.5% [97.7, 99.1] at 524,288. The rest needs Red, DefEq or Check ghosts on the statement, as in the first census.
- The largest irreducible judgment-mode piece among B units is 0.84 of the 131,072 budget (κ = 1.5), from `CliffordAlgebra.toBaseChange_comp_reverseOp`. The margin there is thin.
- The 1.0M to 2.4M-row certificates (several Mathlib units plus the deep-retried ones) split with overhead 1.17 to 1.78. The overhead stays bounded and does not grow with size.

## Class C (emits, over budget, does not split)

| Unit | kind | rule rows / U | C at | irreducible lump |
|---|---|---|---|---|
| `Bialgebra` (Mathlib 133000) | inductive block | 591,471 / 701,097 | 131,072 and 262,144 (κ = 1.5); every budget at κ = 1.0, and every budget if A is judged by rule rows | Block admission cannot be split by definition. Its root piece alone costs 165,917: 17,401 rows (5,877 Abs, 3,849 Inst, 3,548 level structural, 2,388 defeq, 903 admission), 63,706 store and 42,405 hash nodes |
| `CategoryTheory.StrictPseudofunctorPreCore` (164450) | inductive block | 132,413 / 168,674 | 131,072 at κ = 1.0 only | block admission |
| `SingularManifold` (278150) | inductive block | 97,019 / 134,914 | 131,072 at κ = 1.0 only | block admission |
| `HasFDerivAt.clm_apply` (44350) | theorem | 886,160 / 1,472,445 | 131,072 at κ = 1.0 only | **root piece**, 135,471: 10,856 rows (mostly level-structural rows and digests), 85,303 store nodes (the declared type plus the value v that `adm-thm` must intern), 19,656 hash nodes |
| `TensorProduct.equivFinsuppOfBasisLeft_apply_tmul` (411150) | theorem | 889,260 / 1,510,269 | 131,072 at κ = 1.0 only | root piece, 142,638: 17,452 rows, 89,268 store, 17,959 hash |
| `CliffordAlgebra.toBaseChange_comp_reverseOp` (460900) | theorem | 1,033,549 / 1,733,929 | 131,072 at κ = 1.0 only | root piece, 165,679: 17,112 rows, 102,631 store, 22,968 hash |

- No Init unit is in C under either conversion.
- **Inductive blocks over budget:** 8 Mathlib-shard blocks were capped at default caps, and all 8 were measured. At κ = 1.5, 7 fit 131,072 and `Bialgebra` fits only 524,288. No Init block exceeds the default cap.
- **The irreducible lump of a theorem is never one judgment.** It is the declaration root piece: the store closure of the declared type and value, which is 85k to 103k nodes in these proofs, plus level work. Making the value term itself exportable, so that the root does not intern v, would remove these cases.

## Class D (no certificate at the raised caps)

| Pop. | Unit | kind | stop at 2M/240 s | peak private | native check | deep retry (16M / 900 s) |
|---|---|---|---|---|---|---|
| Init | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.helper₃._` (3768) | theorem | wall-seconds | 245 MiB | 20.72 ms | resource-limit wall-seconds after 900 s |
| Init | `String.utf8EncodeChar_eq_utf8EncodeCharFast` (3917) | theorem | wall-seconds | 267 MiB | 8.30 ms | resource-limit wall-seconds after 900 s |
| Init | `_private.Init.Data.String.Decode.0.String.toBitVec_getElem_utf8EncodeC` (3931) | theorem | wall-seconds | 96 MiB | 5.51 ms | resource-limit wall-seconds after 900 s |
| Init | `Int8.toUInt8_not` (17315) | theorem | wall-seconds | 1693 MiB | 0.18 ms | resource-limit wall-seconds after 900 s |
| Init | `Dyadic.mul_one` (25077) | theorem | wall-seconds | 297 MiB | 0.04 ms | not retried |
| Init | `_private.Init.Data.Vector.Zip.0.Vector.zipWith_eq_append_iff._proof_1_` (30736) | theorem | wall-seconds | 290 MiB | 10.85 ms | not retried |
| Init | `_private.Init.Data.BitVec.Bitblast.0.BitVec.fastUmulOverflow._proof_1_` (40425) | theorem | wall-seconds | 332 MiB | 34.17 ms | not retried |
| Init | `BitVec.cons_xor_cons` (52367) | theorem | wall-seconds | 232 MiB | not measured | not retried |
| Init | `Int8.div_zero` (53177) | theorem | wall-seconds | 723 MiB | not measured | not retried |
| Init | `ISize.toBitVec32_not` (55627) | theorem | wall-seconds | 1463 MiB | not measured | not retried |
| Init | `Int64.mod_self` (56516) | theorem | wall-seconds | 300 MiB | not measured | not retried |
| Init | `_private.Init.Data.UInt.Bitwise.0.UInt64.shiftLeft_add._proof_1_2` (57851) | theorem | live-rows | 2852 MiB | not measured | resource-limit private-mib after 13 s |
| Mathlib | `Real.mk_pos` (12200) | theorem | wall-seconds | 196 MiB | 5.32 ms | resource-limit wall-seconds after 900 s |
| Mathlib | `_private.Mathlib.Topology.EMetricSpace.PairReduction.0.PairReduction.p` (232450) | definition | wall-seconds | 815 MiB | 1.22 ms | not retried |
| Mathlib | `RKHS.Add'.projection` (273600) | definition | private-mib | 3075 MiB | 48.31 ms | resource-limit private-mib after 75 s |
| Mathlib | `Rat.cast_nnratCast` (320000) | theorem | wall-seconds | 512 MiB | 6.48 ms | not retried |
| Mathlib | `_private.Std.Http.Data.URI.Encoding.0.Std.Http.URI.hexDigit_isHexDigit` (331000) | theorem | wall-seconds | 1072 MiB | 10.62 ms | not retried |
| Mathlib | `EuclideanSpace.volume_closedBall_fin_three` (712650) | theorem | live-rows | 3027 MiB | 25.79 ms | resource-limit private-mib after 48 s |
| Init | `…ByteArray.utf8DecodeChar?.toBitVec_eq_of_parseFirstByte_eq_twoMore` (4213) | theorem | wall-seconds | 1689 MiB | 0.14 ms | **ok after 750 s, 2,389,881 rows**: B at all budgets (223 / 112 / 20 proofs, overhead 1.73 / 1.43 / 1.17; aux-only insufficient) |
| Init | `…String.le_skipContinuationBytes._proof_1_2` (19646) | theorem | wall-seconds | 298 MiB | 0.06 ms | **ok after 694 s, 68,828 rows**: A |
| Mathlib | `AlgebraicGeometry.Scheme.Opens.iSupOpenCover._proof_1` (137350) | theorem | private-mib | 3081 MiB | 8.70 ms | **ok after 114 s, 1,767,062 rows**: B (175 / 39 / 19 proofs, overhead 1.78 / 1.51 / 1.32) |
| Mathlib | `TopCat.Presheaf.SubmonoidPresheaf.localizationPresheaf._proof_2` (332150) | theorem | private-mib | 3072 MiB | 172.23 ms | **ok after 59 s, 1,665,032 rows**: B (171 / 85 / 43 proofs, overhead 1.62 / 1.45 / 1.32) |
| Mathlib | `WithVal.instNumberField` (501700) | theorem | wall-seconds | 2113 MiB | 10.95 ms | **ok after 850 s, 58,486 rows**: A |

Term sizes: these are distinct DAG nodes of the stored type and value (tree size in brackets), for the Init D units.

- `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.helper₃._proof_1_1`: type 64 (155), value 646 (24355)
- `String.utf8EncodeChar_eq_utf8EncodeCharFast`: type 11 (11), value 3488 (212549)
- `_private.Init.Data.String.Decode.0.String.toBitVec_getElem_utf8EncodeChar_zero_o`: type 36 (45), value 325 (3355)
- `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.toBitVec_eq_of_pars`: type 66 (161), value 60 (149)
- `Int8.toUInt8_not`: type 20 (25), value 14 (15)
- `_private.Init.Data.String.Lossy.0.String.le_skipContinuationBytes._proof_1_2`: type 45 (107), value 411 (8367)
- `Dyadic.mul_one`: type 25 (33), value 100 (647)
- `_private.Init.Data.Vector.Zip.0.Vector.zipWith_eq_append_iff._proof_1_7`: type 93 (227), value 1131 (208151)
- `_private.Init.Data.BitVec.Bitblast.0.BitVec.fastUmulOverflow._proof_1_10`: type 48 (175), value 444 (37145)

What this shows:
- **Most D units are deadline hits with little memory.** 18 of the 23 units stopped at 240 s, and 10 of those 18 used under about 340 MB. These are small statements with small proof terms, between 14 and 3,488 DAG nodes. The native kernel checks them in milliseconds. In Init the subjects are `String.Decode`/UTF-8, `IntN`/`ISize`/`BitVec`, `Dyadic` and `Vector` lemmas, and their native step lists contain literal arithmetic (`gcd`, `mul`, `pow`, `sub`, `mod`) and `decide`-style reductions.
- **Recovered units:**
  - Some D units do become large: 4213 is 2.39M rows from a 60-node proof value; 137350 and 332150 are 1.77M and 1.67M. All three split under judgment cuts at every budget. Their row mix is 58 to 60% substitution, 26 to 33% reduction and 6 to 11% defeq, which is the same shape as the units that split in the first census.
  - `WithVal.instNumberField` took 850 s yet produced only 58,486 rows, which is class A. The 240 s deadline is therefore partly recorder search time, unrelated to certificate size.
- **Still failing:** 3768, 17315 and `Real.mk_pos` hit 900 s; the first and last used only about 235 MB. `RKHS.Add'.projection` and `EuclideanSpace.volume_closedBall_fin_three` hit 6 GiB of private memory within 75 s.
- **Shape evidence I could not collect.** The harness emits no partial derivation at a cap. The live row count at the moment of stopping is not recorded, so the partial shape (share of substitution, reduction and typing rows) cannot be measured with this binary. It would need a `recorder-metrics` build, which I did not make.
- **Confidence.** Every D unit that did emit split, with no exception. The mechanism behind the rest (search and rollback time, memory growth in literal-heavy reductions) does not suggest an unsplittable lump, and no lump larger than the root piece has been seen anywhere. My judgement is that most D units would split if they emitted. That is a judgement, not a measurement. The bounds above (D all failing versus D all splitting) are the honest interval.

## Class E

- E is empty in both samples, both at raised caps and in the strata reruns: the 1,000-unit Init ok check, the 157 old Init refusals and defects (151 ok, 6 capped), and the Mathlib shard (0 uncovered, 0 defect). The upper bound is 0.28% for Init and 0.32% for the Mathlib shard.
- The quotient refusals of `coverage-init.json` and `coverage-mathlib-shard.json`, and the 11 Init `structure-eta-major-mismatch` defects, are gone in the current code.
- `structure-eta-major-mismatch` defects still occurred at raised caps in older samples (`coverage-benchmark-2/init-raised-sample`: 7 of 268). None occurred in mine, but a residual E of a few tenths of a percent cannot be excluded.

## Extrapolation to all of Mathlib

- Units: 722,128 (from the full native scan `coverage-mathlib-native.json`).
- Scaling the shard by 50 gives about 716,000 units covered and about 6,000 [3,200, 10,800] in D at the raised caps, under the assumption that shard 0/50 is representative.
- The shard is a systematic every-50th draw, not a random sample. The intervals carry only the within-shard sampling error, and any periodic structure in export order is not captured.

## What this measurement does not tell us

- **Cost model.** The planner is greedy and the cost model treats a store row like a rule row. It does not model padded AIR heights, accumulator and ghost-leaf cost, or the soundness of importing ranked judgments.
- **Memory.** κ maps the tool's unit onto the planner's memory formula through U/N of unsplit certificates. Whether a piece of cost κ·b really proves within the stated GiB has not been measured.
- **Recorder determinism.** Deadlines depend on machine load. Seven of my D units ran while another agent used about 7 cores.
- **D units.** The splittability of D units that never emitted is unmeasured.
- **Old-ok stratum.** The Init old-ok stratum is assumed A from the 1,000-unit check and the project's prior root-match evidence, not rerun in full.
- **Small samples.** The Mathlib inductive-block and definition shares are small: 15 definitions and 8 blocks.

## Where the brief was wrong or incomplete

- **Init scan currency.** The "most recent" Init scan in the reports (`coverage-init.json`, `331e1aa`) is stale: it predates reuse, quotients and Strings. There is no current full Init scan. I re-stratified instead of rerunning it.
- **Mathlib scan.** The Mathlib report file is stale too, but a current shard exists in `target/review-resolution/mathlib`.
- **D is not a size class.** Deadline D units are not large derivations: the native kernel checks them in milliseconds. The cap that binds is the recorder's search time. Raising the row cap would not have helped, which is why the deep retry used a longer deadline instead.
- **Budget conversion.** Budgets in rule rows do not translate one to one into the tool's cost; κ is between 1.5 and 1.6. I report both κ = 1.5 and 1.0.
- **Lost run.** My first deep-retry wave B failed to start (its keep directory already existed), which cost about 45 minutes. The rerun is included.

## Files

All under `/root/vlean/target/cut-census-2/`:
- `units-k1.5.json`, `units-k1.0.json`: per-unit results after the deep retries.
- `*-raisedonly.json`: the same at raised caps alone.
- `tables-k*.json`: the classification tables.
- `final.json`: the auxiliary-lemma-only coverage.
- `selection.json`: populations, samples and seeds.
- `results/*.json`: raw cut-census output.
- Per-unit coverage records: `ir/`, `mr/`, `ok/`, `deepa/`, `deepb/`, `deepm/`, `nat-init/`, each with `units.ndjson`.
- `termsize-init-D.json`.
- Code: `rc/` (the patched tool), `watcher2.py`, `analyze.py`, `final.py`, `termsize.py`.

## Reproduce

```sh
W=/root/vlean/target/cut-census-2; cd $W
# tool (scratch crate with an empty [workspace] table)
(cd rc && CARGO_TARGET_DIR=/root/vlean/target cargo build --release --offline -j 2) && cp /root/vlean/target/release/cut-census cut-census.bin
cp /root/vlean/target/release/vlean-coverage vlean-coverage.bin
# selections: see selection.json (seeds 2026112001..5)
export VLEAN_COVERAGE_BINARY=$W/vlean-coverage.bin
nohup python3 watcher2.py &   # analyses certs/*/[0-9]*.bin with CC_BUDGETS=131072,262144,524288,196608,393216,786432, then deletes them
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=9G python3 /root/vlean/scripts/coverage.py /root/vlean-ext/exports/init.ndjson ir --delegated-memory --jobs 3 --working-set-mib 9000 --indices init-raised-sel.json --max-rows 2097152 --seconds 240 --private-mib 3072 --keep certs/ir
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=16G python3 /root/vlean/scripts/coverage.py /root/vlean-ext/exports/mathlib.ndjson mr --delegated-memory --jobs 2 --working-set-mib 16000 --indices mathlib-raised-sel.json --max-rows 2097152 --seconds 240 --private-mib 3072 --keep certs/mr
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=3G python3 /root/vlean/scripts/coverage.py /root/vlean-ext/exports/init.ndjson ok --delegated-memory --jobs 1 --working-set-mib 3000 --indices init-okcheck-sel.json
# deep retries (deepa-sel.json, deepb-sel.json: init; deepm-sel.json: mathlib)
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=12G python3 /root/vlean/scripts/coverage.py /root/vlean-ext/exports/init.ndjson deepb --delegated-memory --jobs 2 --working-set-mib 12000 --indices deepb-sel.json --max-rows 16777216 --seconds 900 --private-mib 5120 --keep certs/deepb
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=16G python3 /root/vlean/scripts/coverage.py /root/vlean-ext/exports/mathlib.ndjson deepm --delegated-memory --jobs 1 --working-set-mib 16000 --indices deepm-sel.json --max-rows 16777216 --seconds 900 --private-mib 6144 --keep certs/deepm
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=3G python3 /root/vlean/scripts/coverage.py /root/vlean-ext/exports/init.ndjson nat-init --delegated-memory --jobs 1 --working-set-mib 3000 --native-only --indices nat-init-sel.json --seconds 300
python3 termsize.py /root/vlean-ext/exports/init.ndjson d-names-init.json > termsize-init-D.json
for k in 1.5 1.0; do python3 analyze.py $k; NODEEP=1 python3 analyze.py $k; done; python3 final.py
```
