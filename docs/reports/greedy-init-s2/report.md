# S2. Greedy batches on Lean `Init`

The input is the 58,547-unit export with SHA-256 `93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`. The four v3 coverage files and their hashes are in the [S1 record](../s1-init-estimates.json). They comprise the full default-cap scan and S1's completed probes. S2 performed no raised-cap retries. The machine has 16 cores, 30.6 GiB RAM and no swap. Every S2 timing uses eight Rayon threads, one job at a time, with a 10 GiB cgroup limit and swap disabled. Stage peaks are cgroup charges. Planning peaks are maximum resident process sizes from GNU time. The historical baseline used 16 Rayon threads and the preceding key set.

## Admission and readiness

K keys block facts by block identity and uses disjoint admission intervals. A later container lookup uses the admission rank of its in-batch provider. Imported interfaces provide rank zero. The v3 `block-type` and constructor openings use the same authenticated member address in either role. Two nested compilations receive distinct private names. The emitter retains those names and frozen interfaces until materialization, then rolls back temporary slots, names and arena storage on success or error.

Reference replay used to visit ordinary family hashes before seeding nested public member addresses. The `RoseBox` fixture reproduced a rejection at `adm-family-block` when its constructor type referred to the preceding nested `Rose`. Replay now seeds the same address claims as K and validates them at publication. Whole-block export is a planner policy. A partial public export still has a valid kernel interpretation. The certificate worker checks the plan's complete public member sequence against the export even on cache reuse. Keeping every public type, constructor and recursor together gives readiness and strict exclusion the same unit.

The executable planner fixes the original eligible prefix for `--first` or selected members for `--name`. It checks singletons for implicit imports and actual resource use. It picks a fitting ready unit that uses the current batch first, breaking ties by export index, and considers smaller ready units when a larger candidate cannot fit. A failed packed replay bisects the admission sequence. The first half can supply imports of the second, and each half checks its before boundary. Assume mode retains only the external cores a successful certificate actually imports. Estimate mode reads the scan and syntactic edges without materializing certificates.

## Capacity and measured fits

K has 203 AIRs at application log height 24 and stacked-width limit 2,048. Each key height inequality must hold, including the strict weighted LogUp bound below 2,013,265,921. The 948-slot natural-product group alone consumes 1,988,100,096 interactions at height 2²¹. Other active tables share that allowance. L's leaf preset has log height 21 and width 2,048. At most 2²¹ export leaves fit, import count must be strictly below 2²¹, and the cumulative import path rows, counting one end per path, must fit 2²¹. Each import and anchor opening has at most 256 levels. The fixed L key uses 1,991 of the 2,000 registered columns. J0 and J use internal log height 19 and stacked width 512.

The calibration used the greedy planner at `b01219c`, before the new memory reserve. Run `plan --strict --first 1200` with the four coverage inputs shown below, setting `--rows` to 607207 or 250000 as appropriate. The first measurement applied the previous 10,240 MiB fit to a strict greedy plan with 1,200 eligible units. Batch 0 packed 646 units with 763 public exports and no imports. Its 607,201 summed scan rows replayed to 504,024 rule rows. The certificate worker took 23.96 s and peaked at 1.73 GiB. Kernel trace setup took 18.78 s. It produced 140,228,470 padded cells with maximum height 2¹⁸ and nine common stacked columns. The prover reached the 10 GiB cgroup limit and the scope reported `oom-kill` at 46.94 s. The expression store's arity-two table alone occupied 65,011,712 padded cells. Linking requires a verified child proof.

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

## Default budget and recovery

The default uses two limits, 250,000 rule rows and 10,240 MiB. For R rule rows and X expression-store rows, the planner estimates 1,000,000 + 160R + 256X padded cells and reserves 1,700 + ceil(112 × cells / 2²⁰) MiB. At 10,240 MiB the actual-cell check therefore accepts at most 79,953,920 padded cells. Records lacking a measured X use ceil(R/2). The coefficient includes working memory beyond the trace matrices. Extra rows near an AIR's next power of two can double its allocation. R alone missed the arity-two expression cost in the failed fit.

The final worker also replayed the saved oversized candidate through preflight. It rejected 140,228,470 padded cells at a projected 16,679 MiB, named the smaller-row continuation and published no proof.

The packer accumulates singleton R and X, then rechecks both after shared replay. If the projection uses at least half of the variable memory allowance, it builds the actual traces once for that candidate and applies the same working-set reserve to their padded cells. It bisects groups that fail. Every fresh K worker checks the actual padded-cell reserve before calling the prover. These measurements provide an empirical margin, not an upper bound on process memory for all possible algebraic traces. If a scope still exhausts its allowance, repeat the plan with the same selection and coverage, lower `--rows`, and use the same output directory. For an indivisible singleton, the worker identifies the unit for `--failed-unit`. In strict mode this also excludes its dependents. Then rerun the pipeline. Reuse validates statement-keyed artifacts against the new plan.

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

## All of Init in strict estimate mode

| Inputs and policy | Batches | Covered | Excluded | Imports | Proof-only h | Plan + pipeline h |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Old records, old grouping, 135k | 1,471 | 32,515 | 27,464 | 139,498 | 43.46 | unmodelled |
| Fresh v3, old grouping, 135k | 1,408 | 37,397 | 22,582 | 163,856 | 41.60 | unmodelled |
| Fresh v3, S2 reserve, 135k | 487 | 37,397 | 22,582 | 112,003 | 16.23 | 19.74 |
| Fresh v3, S2 default | 263 | 37,397 | 22,582 | 86,968 | 9.76 | 12.26 |

| Input and policy | Dependency | Resource limit | Over budget | Uncovered | Recorder defect | Not attempted |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Old records, old grouping, 135k | 21,284 | 5,549 | 455 | 148 | 27 | 1 |
| Fresh v3, old grouping, 135k | 18,324 | 4,257 | 1 | 0 | 0 | 0 |
| Fresh v3, S2 reserve, 135k | 18,324 | 4,257 | 1 | 0 | 0 | 0 |
| Fresh v3, S2 default | 18,325 | 4,257 | 0 | 0 | 0 | 0 |

The old proof-only column models K, L and joins. The new wall column also models planning, certificates, launches and final verification. Every S2 projection assumes sequential eight-thread workers. Full preflight and certificate replay were performed only on the measured selections. Static estimates can miss implicit dependencies that executable planning discovers. The 3,450-unit estimate counted 5,263 imports against the executable plan’s 7,250. At 250,000 rows the expression reserve changes placement and adds 1,221 estimated imports with the same batch and coverage counts as row-only v3. The default has 262 binary joins, one lift and maximum import depth 19.

| Summed row cap | Independent batches / imports | Old records, Rust row-only batches / imports | Fresh v3, Rust row-only batches / imports |
| ---: | ---: | ---: | ---: |
| 135,000 | 538 / 98,356 | 538 / 98,560 | 487 / 112,003 |
| 250,000 | 300 / 75,976 | 300 / 76,132 | 263 / 85,747 |
| 607,207 | 124 / 52,307 | 124 / 52,377 | 109 / 61,219 |

The independent estimate used the 15 historical records, simulated syntactic edges, and projected 13.9, 8.9 and 5.1 hours respectively. The Rust packer reproduces all three batch counts and coverage levels with the old records. Import totals differ by 204, 156 and 70. The Python reconstruction records explicit constant nodes and, for blocks, walks recursor types and rule right-hand sides. The Rust importer also records the named type of a primitive projection and forms block dependency sets from type and constructor types. Those different edge sets can also change greedy tie breaks. The independent 5.1-hour estimate was conditional on 607,207 rows fitting in 10 GiB. The first actual K measurement reached the cgroup limit. The row-only columns retain that old reserve solely to isolate the effects of packing and rescanning. S2 uses the expression and padded-cell reserve in production. The v3 scan covers the six previously uncovered quotient-related declarations, including `funext`. The extra successful units and their strict dependents change both the workload and the graph. [Independent estimate](../greedy-init-estimate.md) · [All eight full-library estimates and both prefix predictions](estimates.json).

| Default projection | Hours |
| --- | ---: |
| certificate | 1.457 |
| final | 0.003 |
| join | 2.871 |
| kernel | 4.307 |
| link | 2.583 |
| planning | 1.008 |
| worker_launch | 0.035 |

The model charges 16.8 + 0.000055R seconds for planning and 15.7B + 0.000017R for certificates, with R summed scan rows and B batches. For each batch let V be projected MiB above the fixed 1,700 MiB. K costs 34.5 + 0.0030V seconds. L costs 30 + 1.15 × max(ceil(V/1,792) − 1, 0) + 0.00014 × path rows. Unary and binary J0 jobs cost 33.4 and 49.4 s. A recursive unary lift measured 18.6 s. Binary J averaged 29.2 s over J0 and 29.3 s over J. Production J0 rebuilds a child link key for each input. Final verification costs 10.1 s and launches add 0.12 s per worker. The full-library times extrapolate the observed eight-thread sequential jobs.

The two measured selections also quantify the model’s fit. Their estimates use static scan rows and syntactic imports, including any resulting difference in batch count. These are in-sample comparisons.

- 35 units. Estimate 1 batch and 2.09 pipeline minutes. Measured 2.08 minutes.
- 3,450 units. Estimate 20 batches and 50.49 pipeline minutes. Measured 50.77 minutes.

## Reproduce the strict plans and check the publication

Use the export and S1 coverage files with the hashes recorded above. The executable planner performs singleton replay and validates the resulting group boundaries. `estimate` uses the saved scan measurements and static declaration references. The binary accepts repeated `--coverage` arguments. Add `--chunk-rows 0` to the historical planning and estimate commands below when using today’s planner.

```bash
export CARGO_TARGET_DIR=/root/vlean/target CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=8
input=target/c3-native-init.ndjson
coverage=()
for scan in init-full raised-budget-coverage probes coverage; do
  coverage+=(--coverage "target/s1/$scan/units.ndjson")
done
for count in 35 3450; do
  run="target/s2-reproduce/init-$count"
  target/release/vlean-plan plan "$input" "$run" --strict --first "$count" "${coverage[@]}"
  target/release/vlean-plan run "$input" "$run"
done
target/release/vlean-plan estimate "$input" target/s2-reproduce/estimate --strict "${coverage[@]}"
pub=docs/reports/greedy-init-s2/theorems
for theorem in Nat.add_assoc Array.ext Bool.and_assoc; do
  target/release/vlean-verify "$input" "$pub/$theorem.policy.json" \
    "$pub/$theorem.opening.json" "$pub/final.proof"
done
```

The published opening JSON carries the leaf and each sibling digest with its direction. The verifier receives the theorem name, allowed axioms and after root in the policy. The three accepted policies have empty before trees and empty axiom allowlists. The outside policy requests `Int.mul_add` against the same verified publication.

## S2 pair reviews

Claude Opus 5.5 performed both read-only pair reviews. Before implementation, the reviewer traced block-root identities, ranks, v3 hash openings and fresh nested names. The reviewer identified the untested case of an admitted container, private `ConstInfo` and name cleanup, the missing multi-unit recording cap, implicit imports and non-additive padding. The three mixed K fixtures, failure cleanup, singleton replay, empirical working-set reserve and direct L/J0 fits address those findings. The scan format keeps the existing expression and rule counters. Exact imports and the large-group padded traces are available in executable planning. Bisection follows admission order so each successful prefix can serve its suffix.

The second reviewer inspected the implementation and targeted logs through `da2dc81`. The review found no invalid statement accepted. R1 pointed out that a live row can contain a disabled provider. The host now evaluates the provider's own enable gate as well as validity or member selection. Two live rows with the same levels hash message exercise this distinction. R2 replaced a conditional debugger assertion with unconditional witness construction and a check for the specific unbalanced range bus in the forward-rank case. R3 added a replay failure with two splits, cross-half dependencies, and an unaffected neighbouring group. R4 identifies the singleton for `--failed-unit` when a lower row limit cannot split it. R5 required the full pipeline resume and cache test after reordering. The formal workspace run includes that test. The before and after pin comparison covers all four cache commitments and all four pre-hashes.

## S1 review resolutions

The [independent S1 review](../reviews/s1-sponge.md) identified six follow-ups.

- F1. With N = p⁸, the local cost N/h has log₂ 106.26 for one honestly anchored info. The pair estimate divides by √M, giving 98.26 at M = 2¹⁶ and 92.26 at the K range M = 2²⁸ before trace limits. Hashing §2, DESIGN §7.4 and question 20 give all three figures. On 2026-11-20 the owner confirmed decision 87 after seeing the corrected values. Inline recursor metadata and pins are retained.
- F2. The S1 revision-table entry for `adm-nested-block` now compares its old and v3 hash-opening premises. The catalogue rule itself is unchanged.
- F3. Section 7.1 and question 22 now distinguish the full Poseidon2 permutation P from its eight-limb compression output.
- F4. A link must-reject case checks both H(87,0) and the all-zero digest in place of the v3 empty import fold. The valid zero-import row is the positive control.
- F5. Section 10.18 describes the old axiom allowlist and the old long-Nat collision work assumption for proofs pinned to the old keys.
- F6. Section 10.18 identifies the S1 worker’s pair reviews and separately links the independent S1 review in the review record.

## Final acceptance

The release workspace suite passed 423 tests with one ignored and zero failures in 39.50 minutes. It ran alone with eight Rayon threads, one Rust test at a time, at most eight build jobs, `CARGO_TARGET_DIR=/root/vlean/target`, and `systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 cargo test --release --workspace`. The pipeline test `verify_and_resume_phase_a` passed after the greedy reordering. `cargo fmt --all -- --check` and `cargo clippy --workspace --release --all-targets -- -D warnings` both passed. The local key tool regenerated K, L, J0 and J. Every cache commitment and VK pre-hash equals both the S1 key record and DESIGN §10.18. A final run of the release verifier against the committed proof, policies and sibling paths reproduced all three unconditional result records and the outside-theorem rejection.

The first workspace attempt found two negative tests tied to the CPU filler's older choice of provider. With a type or value binding disabled, the correct witness has an unsatisfied ranked lookup. The quotient test now checks the `ConstType` bus. The definition import address test keeps the required value binding enabled to isolate the address equation, and a separate missing-value-binding case requires a failed lookup sum. Both targeted tests and the complete rerun passed.

## Follow-up and local files

The full-library plan is an estimate. The strict publications above cover the two measured selections. Raised-cap retries of the 5,165 historical default-cap cases were outside S2. The fresh S1 default scan stopped on 4,261 units, with 4,257 remaining after S1’s already completed probes. A future coverage study can retry these units separately and recompute the transitive strict exclusions.

After retaining the publications and evidence here, the disposable S2 working files are under `target/s2/`. They include the failed cap scope, pilot, calibration workers, duplicated certificates, intermediate K/L/J proofs, frozen binaries, diagnostic helpers, estimate directories and draft files. S2 left the measurement and planning files in place. The pinned export and the four S1 scan inputs are needed to reproduce the plans.
