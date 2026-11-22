# G8 independent verification

Reviewer worktree: `/root/.t3/worktrees/vlean/31af0cf5-281f7b8ea0227e63` at `07ea7b7`.
Build directory: `/root/.t3/worktrees/vlean/31af0cf5-281f7b8ea0227e63/rv/build` (913 MB), scratch in `rv/s`, `rv/tmp`.
Nothing under `/root/vlean` was written except this file.

## Verdict

**Accepted with required changes.**

Everything checked in the artefacts reproduced. That covers both 4411 native verifications, the plan arithmetic, the import-before-export order, all 126 piece replays, the census counts, the survey counts, the K phase tables, the key hashes and the planner tests. I found no change to rules, circuit constraints, hashing, the certificate format, parameters or keys. The required changes are all in the documents. None is a soundness issue.

Required changes:

1. **ROADMAP follow-up was silently retired (R1).** The open item "Reduce recorder memory for the 48690 surrogate proof (12 GiB limit)" was rewritten into a ticked item, "Record the full 48690 surrogate witness". That ticked item says "the 12 GiB target remains open", but no open item for it remains. It is the item that decides whether a 16 GB host works. Restore it as an unticked follow-up.
2. **Thread count missing from the 4411 stage timings (R2).** The 4411 pipeline ran with `RAYON_NUM_THREADS=8` (`target/g8/run4411.sh`, `resume4411.py`). The K fixed-cost runs and the 48690 K workers used 16 threads (`plan48690.sh`). Neither `report.md` nor DESIGN §10.26 says so. As a result the K 54.9 s, Link 33 s and Join 49 s figures read as if they were comparable with the 20 s 16-thread K fixed cost, and they are not. At 16 threads, 48690 K pieces of about 60 M cells took 36.6–38.5 s, against about 53 s for 4411 pieces at 8 threads. State the thread count next to both tables.
3. **The headline in `k-fixed-cost.md` needs a width limit (R3, nit).** The worker's "17–18 s" is correct: commitment row hashing plus digest layers plus WHIR after column batching comes to 17.59 / 17.98 / 16.96 s. Commit plus all of WHIR is 18.68 / 19.28 / 19.01 s. The bold headline should say that the size independence was measured only up to stacked width 8 (≤ 2^27 ≈ 134 M cells). The body notes that wider stacks can grow; the headline does not.
4. **Wording for 16 GB (R4, nit).** "Requires external preparation of 48690" should also say that the 48690 cutter (12.17 GiB RSS) does not fit in 16 GB less the 4 GiB reserve. Preparation has to include cutting, not only recording.

## Findings, ranked

| # | Severity | Finding | Evidence / reproduction |
|---|---|---|---|
| R1 | Medium (documentation, plan integrity) | An open ROADMAP follow-up was converted into a different, ticked item, which drops the 12 GiB recorder target from the open list. | `git diff 5bcd48f 07ea7b7 -- ROADMAP.md`. The removed line is "- [ ] Reduce recorder memory for the 48690 surrogate proof. The 12 GiB limit was reached…". The added line is "- [x] Record the full 48690 surrogate witness… The 12 GiB target remains open…". |
| R2 | Medium (measurement reporting) | The 4411 K/Link/Join timings are 8-thread figures and the documents do not say so. Any time model that mixes them with the 16-thread K phase data is skewed. | `grep RAYON /root/vlean/target/g8/run4411.sh /root/vlean/target/g8/resume4411.py /root/vlean/target/g8/plan48690.sh`. The 48690 K workers in `48690-stopped.json` took 36.6–38.5 s for 60.1–70.8 M cells. The 4411 K fit is 33.8 s + 0.307 s/Mcell (8 threads). |
| R3 | Nit | The `k-fixed-cost.md` headline does not limit the size independence to width ≤ 8. Its 17–18 s figure is correct. | The recomputation from the raw spans is in section E below. |
| R4 | Nit | The 16 GB row does not mention that the cutter also does not fit. | `48690-plan.json` `planning_process_rss_kib` = 12,756,944 KiB = 12.17 GiB. 16 GB = 14.90 GiB; less 4 GiB that leaves 10.90 GiB. |
| R5 | Informational (planner, not soundness) | `report.md` cites "The G7 key generator was run against 5bcd48f and 25b7bd83", not against `07ea7b7`. This is harmless: `git diff 5bcd48f 07ea7b7 --stat` touches no crate other than `vlean-plan`, and the keys come from a `vlean-join` example. | `git diff 25b7bd8 07ea7b7 --stat` lists only docs, DESIGN.md and ROADMAP.md. |
| R6 | Informational (cutter) | I found no path by which the cutter can make an invalid split look valid to the planner. In any case K, Link and Join would reject one. See section F. | Code read of `cut.rs`, `cut/partition.rs`, `cut/stores.rs`, `recorded.rs`, `pipeline.rs`, `pieces.rs`. |

Reproduction setup used for everything below:

```bash
W=/root/.t3/worktrees/vlean/31af0cf5-281f7b8ea0227e63; cd $W
export CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_BUILD_JOBS=8 CARGO_TARGET_DIR=$W/rv/build TMPDIR=$W/rv/tmp
systemd-run --scope -q -p MemoryMax=12G -p MemorySwapMax=0 cargo build --release --locked --offline \
  -p vlean-plan --bin vlean-plan --example census_prove
systemd-run --scope -q -p MemoryMax=12G -p MemorySwapMax=0 cargo build --release --locked --offline \
  --bin vlean-verify --bin vlean-refcheck
```

## Per-claim table

Legend: **R** = reproduced by recomputation or re-execution; **I** = inspected only; **N** = not checked.

### A. 4411 proofs

| Claim | Status | Result |
|---|---|---|
| Conditional proof accepted by the native verifier | **R** | `vlean-verify --allow-conditional <export> policy opening 4411-conditional.proof` accepted in 22.9 s and printed "conditional result rests on 337 premises; theorem among premises: false". The output JSON is byte-equal to the archived `4411-conditional-verification.json.gz`. `before_root` equals the manifest and `root` equals `after_root`. |
| From-empty proof accepted, zero assumed entries | **R** | `vlean-verify --strict-publication manifest …` accepted in 20.7 s with `conditional:false`, `assumed_triples_in_leaf_order: []`, `before_basis:"empty"` and `theorem_assumption_index:null`. The output is equal to the archive. |
| Opening contains the declaration of 4411 | **R** | The opening address, axioms and axiom-set digest equal the manifest entry `_private.Init.Data.Array.Extract.0.Array.extract_append._proof_1_1`. The verifier's `address` and `info` equal it too. |
| No temporary judgment leaf in the after-root | **R** | The strict manifest `after` has 337 named `entry` leaves and one `batch` (the theorem), with no unnamed leaf. The strict verifier folds this manifest against the export. The conditional and closed after-roots are equal. The opening path has a single sibling, which equals the conditional before-root (the 337-entry tree). |
| Core fields equal unsplit recording and importer | **R** | `4411-floor.json` `source_export_triple` equals the manifest entry (address, info) and the opening `axiom_set`. `4411-plan.json` `declaration` (importer-resolved) equals the manifest entry in name, address, info and axioms. |
| Peak 7.20 GiB per K worker | **I** | `4411.json` stages: K peak 7,730,974,720 B = 7.20 GiB, Link 4,121,595,904 B = 3.84 GiB, Join 3,968,573,440 B = 3.70 GiB. These are cgroup peaks I did not re-run. |

Commands:

```bash
S=rv/s G=docs/reports/judgment-split/g8 E=/root/vlean/target/c3-native-init.ndjson
for v in conditional closed; do for f in manifest opening policy; do zcat $G/4411-$v-$f.json.gz > $S/4411-$v-$f.json; done; done
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 rv/build/release/vlean-verify --allow-conditional $E \
  $S/4411-conditional-policy.json $S/4411-conditional-opening.json $G/4411-conditional.proof
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 rv/build/release/vlean-verify --strict-publication \
  $S/4411-closed-manifest.json $E $S/4411-closed-policy.json $S/4411-closed-opening.json $G/4411-closed.proof
```

### B. Cut plans

Script: `rv/s/plancheck.py`, run on `/root/vlean/target/g8/4411-adaptive/plan.json` (the proved plan) and `/root/vlean/target/g8/48690-split/plan.json`.

| Claim | Status | 4411 | 48690 |
|---|---|---|---|
| Pieces | **R** | 21 | 105 |
| Total rows / cells | **R** | 2,805,984 / 1,275,229,464 | 9,083,568 / 4,507,170,540 |
| Max rows / max cells | **R** | 149,999 (piece 13) / 71,805,204 (piece 15) | 150,000 (piece 15) / 72,625,254 (piece 35) |
| Distinct judgment exports | **R** | 3,930 | 3,775 |
| Largest interface / judgment-only interface | **R** | 1,211 / 876 | 482 / 268 |
| Every judgment import is exported by an *earlier* piece (matched on payload address/info/axioms) | **R** | 0 violations | 0 violations |
| Every exported judgment is consumed later | **R** | yes (0 unused) | yes (0 unused) |
| Final export is the declaration alone | **R** | Only piece 20 exports a declaration, and it exports nothing else. | Only piece 104 exports a declaration, and it exports nothing else. |
| Batch before/after chain is contiguous | **R** | yes | yes |
| Modeled upper MiB | **R** | 9,370 | 9,458 |
| Standalone replay | **R** | All 21 accept and are identical to `4411-replay.txt`. | All 105 accept and are identical to `48690-replay.txt`. This includes the largest by rows (15), the largest by judgment imports (7, 191 imports), the largest by cells (35), and the first and last pieces. |
| Replay import/export counts equal the plan | **R** | yes | yes |

Total replay time was 31 s for the 105 pieces and 10 s for the 21, each in a 10 GiB scope.

```bash
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 rv/build/release/vlean-refcheck \
  $(ls /root/vlean/target/g8/48690-split/pieces/*.bin | sort -V)
```

Coverage: the plan format does not map pieces to source rows, so I cannot check row by row that the pieces cover the unsplit derivation. What I can check is sufficient for the declaration-level property. Each piece replays as a sound conditional derivation of its exports from its imports. Every judgment import matches an earlier export. The only declaration export is the last piece's, and it equals the importer's entry. Composed, these derive the declaration from the declaration imports alone (337 for 4411, 217 for 48690).

**What "all 105 pieces replay" does and does not establish for 48690.** It establishes that the split is logically correct under the reference checker: each piece is valid on its own, the import/export order is well founded, and the final export is the declaration. It does *not* establish any of the following:

- That K accepts the 95 unproved pieces. Replay does not run the AIR constraints. Trace generation ran during the cut, and every layout is within the 10 GiB model.
- That Link authenticates each piece's 0–191 judgment imports and 211–217 declaration imports against the accumulated root. This covers the rank-zero import convention and the new multi-export `canonical` prefix leaves in `pipeline::prefix`.
- That Join and Rearrange discard the 3,775 temporaries.
- That the native verifier accepts the transition.
- Any strict closure from the empty root.

Link, Join and the multi-export prefix tree are exercised on 4411, where interfaces are larger (up to 1,211 entries and 14,290 path rows; 48690's maximum is 482). The most likely 48690 failures are therefore liveness or resource failures rather than logical ones. They remain unproved. All of these checks are in K, Link, Join and the verifier, so a failure would reject a proof, never certify a wrong one.

### C. Survey

| Claim | Status | Result |
|---|---|---|
| 89 of 94 have a plan within 150,000 rows and 10,240 MiB | **R** | `survey.json`: 89 `plan found`, 1 `no plan found`, 4 `not attempted`. Over the 89 plans the maximum largest piece is 150,000 rows and the maximum modeled size is 9,599 MiB (unit 36196, which also has the largest interface, 1,325). The pieces total 393, and 393 + 21 + 105 = 519. Each unit's piece count, maximum rows and maximum cells equal the `accepted piece` lines in `target/g8/survey*/N.log` (53461 from `survey-resumed`). |
| The five without plans | **R** | 38970: 254,034 rows, 63.9 M cells. Interrupted by the 45-minute limit after 7.27 s; its log ends at "partition: 2 groups". The other four were never started because of the same limit: 38992 (253,460 rows, 64.1 M cells), 19303 (252,290 rows, 63.9 M), 19360 (229,700 rows, 110.9 M cells, about 13.5 GiB modeled whole) and 22756 (204,256 rows, 86.9 M, about 11.0 GiB). All five are the smallest of the oversized units. Three exceed only the 250,000-row cap. |
| Replay pieces of two survey plans | **N** | The survey ran plan-only, and no piece files exist under `target/g8/survey*`. Regenerating them would be a cut search, which is out of scope. Each piece was refchecked inside `partition` (`materialize_batch` calls `vlean_refcheck::check`). I inspected that code; I did not re-execute it. |
| "Modeled 10,240 MiB" | **I** | The padded cells are *measured* (`KernelCosts::measure` builds the actual K traces and sums their sizes). The MiB value comes from the regression `1700 + ceil(112·cells/2^20)`; every survey row matches it. That regression is conservative on the measured points: 4411 pieces were modeled at 9,370 MiB and peaked at 7.20 GiB (cgroup); 3949 was modeled at 15,635 MiB and peaked at 13.86 GiB RSS. So the cells are measured and the MiB is the regression applied to them. |

### D. Machine sizing

Script: `rv/s/census.py`, which reads `units.ndjson.gz` and replaces the count-only 48690 with the G8 rows and cells.

| Host | Single-K allowance | Whole / cut (allowance) | Whole / cut (10 GiB cap) | RAM-only whole | 10 GiB slots | Status |
|---|---:|---:|---:|---:|---:|---|
| 16 GB | 10 GiB | 58,451 / 96 | 58,451 / 96 | 58,475 | 1 | **R** |
| 30 GB | 23 GiB | 58,453 / 94 | 58,451 / 96 | 58,529 | 2 | **R** |
| 32 GB | 25 GiB | 58,453 / 94 | 58,451 / 96 | 58,533 | 2 | **R** |
| 64 GB | 55 GiB | 58,453 / 94 | 58,451 / 96 | 58,546 | 5 | **R** |

Further checks, all **R**: all 96 oversized units are theorems. There are 605 inductive blocks; the largest by modeled memory is 16928 (9,541 rows, 4,292,422 cells, 2,159 MiB). The K formula matches the census for every unit.

Peak evidence:

- **16.53 GiB, R from the raw record.** `48690-record.json` `scope_peak_bytes_including_loader` is 17,753,038,848 B, equal to `peak_memory_bytes` in `target/g8/48690-record.log`. `scripts/coverage.py:384–385` documents this as "cgroup memory.peak *including charged cache and kernel memory*". The worker charge was 17,240,141,824 B (16.06 GiB). Sampled anonymous memory was 16,802,572 KiB (16.02 GiB). The true anonymous requirement is therefore about 16.0–16.1 GiB, and 16.53 GiB is an overstatement because it includes the file cache.
- **12.17 GiB cutter, R.** `target/g8/48690-split-cut.time` reads `738.55 12756944`, where the second field is GNU time maxRSS in KiB.

Risks for 32 GB (29.8 GiB physical):

- Concurrent phases. The recorder plus two 7.3 GiB K workers comes to about 31 GiB and would not fit, so 48690 must be recorded and cut alone. Ordinary proving with two workers fits.
- The five unplanned units. They are not a risk: at 32 GB, 19360 and 22756 fit whole within 25 GiB, and the other three are about 8.5 GiB whole with rows just above the cap.
- Link at 1,325 entries. That is only about 9% beyond the measured 1,211, and the measured peaks are flat at about 3.8 GiB.
- The other units' recorders all completed in G7 under 12 GiB.

I found nothing that makes 32 GB insufficient for the measured Init flow.

**My verdict on host size:**

- **16 GB is not sufficient on its own.** The 48690 recorder (about 16.0 GiB anonymous) is above physical RAM, and the cutter (12.17 GiB) exceeds the 10.9 GiB left after the reserve. Every K, Link and Join worker (≤ 7.3 GiB) does fit.
- **32 GB is sufficient** if recording and cutting of 48690 run serially, with about 13 GiB of headroom.
- **64 GB is sufficient and comfortable.** Its main benefit is time: larger packed K batches, of up to about 500 M cells under the model.

None of this transfers to Mathlib. See H.

### E. K fixed cost

Every table cell in `k-fixed-cost.md` is **R**. I recomputed them from the 28 raw spans per run in `k-fixed-cost.ndjson.gz`, with my own interval code rather than `summarize.py`.

| Unit | Commit | LogUp/GKR | Sumcheck | Stacking | WHIR | Prove | Wall | Row hash | Digest layers | WHIR after batching |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 8.42 | 0.79 | 0.07 | 0.09 | 10.26 | 19.66 | 19.98 | 3.82 | 3.89 | 9.88 |
| 3679 | 8.70 | 4.29 | 0.84 | 0.31 | 10.58 | 24.77 | 28.15 | 3.90 | 3.90 | 10.17 |
| 3949 | 8.91 | 15.64 | 2.57 | 1.08 | 10.10 | 38.39 | 56.40 | 3.77 | 3.76 | 9.43 |

The peak RSS values are also reproduced from the raw data: 1,760,216, 3,688,076 and 14,528,988 KiB, which are 1.68, 3.52 and 13.86 GiB.

**My tiny-unit proof** (unit 0, cert sha256 `d23230af…`, the same as the archive; 16 threads; production `census_prove`) took 19.81 s to prove and 20.14 s wall, with 1,760,168 KiB maxRSS and a 513,376-byte proof. The archive has 19.80 / 19.51 s prove and 20.14 / 19.82 s wall, so this matches.

```bash
zstd -dc /root/vlean/target/g7/census-final/pass1/certs/0.bin.zst > rv/s/0.bin
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 env RAYON_NUM_THREADS=16 rv/build/release/examples/census_prove rv/s/0.bin
```

**Does the conclusion follow?**

- Yes, for stacked width 1–8. Commit plus WHIR is 18.7–19.3 s at all three sizes, while the stacked height stays at 2^24 (2^25 codeword rows).
- The variable cost is about 0.28 s/Mcell of wall time. This was measured as (28.15 − 20)/30.2 and (56.4 − 20)/130.5, and it covers trace generation (about 0.12 s/Mcell) plus LogUp/sumcheck/stacking (about 0.15 s/Mcell).
- The data do not cover width > 8 (more than about 134 M cells). That case is exactly the packed batch a 64 GB model would use. Row hashing (8 elements per permutation), encoding and the initial WHIR batching then grow with width, so the "fixed" part is fixed only up to width 8 (R3).
- The 48690 K workers at 16 threads (about 37 s for about 60 M cells) agree with 20 + 0.28 × 60 ≈ 37 s.

### F. Nothing checked changed

| Check | Status | Result |
|---|---|---|
| Eight key hashes equal the values pinned at `5bcd48f` | **R** | `sha256sum` of `target/g8/keys-{before,after}/*` equals `git show 5bcd48f:docs/reports/init-row-census/g7/keys.json` for all eight: K.pk `09260c40…`, K.vk `6133c6cb…`, L.pk `43f8d79e…`, L.vk `e160911a…`, J0.pk `cc8bccf5…`, J0.vk `1e77ceda…`, J.pk `da3dc6e2…`, J.vk `f793091b…`. |
| Keys at `07ea7b7` | **I** | I did not regenerate them. The worker compared `25b7bd8`, but `git diff 5bcd48f 07ea7b7 --stat -- crates/vlean-{circuit,hash,cert,link,join,verify,refcheck,trace,import,coverage} Cargo.toml Cargo.lock` is empty, and the keys come from a `vlean-join` example, so the bytes cannot differ. |
| Diff scope | **R** | Code changes are only in `crates/vlean-plan` (`cut.rs`, `cut/{floor,partition,stores}.rs`, `recorded.rs`, `pieces.rs`, `pipeline.rs`, `select.rs`, `main.rs`, `lib.rs`), in `examples/judgment_cut.rs` and in `tests/workflow.rs`. None touches rules, constraints, hashing, the certificate format or parameters. |
| Planner suite | **R** | `cargo test --locked --offline --release -p vlean-plan --lib --tests -- --test-threads=1 --skip mixed_admissions_verify_with_the_production_kernel --skip verify_and_resume_phase_a --skip judgment_split_e2e` gave 23 passed, 0 failed, 1 filtered (lib) and 2 filtered (workflow). |
| Six row pins | **N** | Not run. They need a `vlean-coverage` build and `docs/reports/init-row-census/test-row-counts.py`. The recorder and port crates are byte-unchanged since `5bcd48f`, so the pins cannot have moved. |

Cutter review. The planner is untrusted, so a planner bug can cost liveness, but K, Link, Join and the native verifier are what reject. I found no soundness-relevant issue.

- `partition` replays the source with `vlean_refcheck::check`, and every emitted piece goes through `materialize_batch → repack_stores → vlean_refcheck::check`.
- Judgment imports take their `core` from the exporting piece's *checked* export (`d.published`).
- The declaration export is compared to the source's checked export ("changed declaration export").
- Crossing edges must point to earlier groups that have an actual premise, and anything else errors.
- Refinement re-packs with the parent's exports as required outputs.
- `stores::restrict` now builds a new certificate instead of mutating one, and the top-level imports and exports are empty, which is equivalent to the old `mem::take`.
- `pipeline::prefix` now builds a canonical tree over *all* of a multi-export piece's leaves, where it previously used `export_payloads[0]`. This is liveness-relevant; 4411 exercised it with up to 762 exports per piece and was accepted.
- The `piece-certificates` stage reads `pieces/{i}.bin` (not content-addressed). Each file is checked against the plan by `check_cert`, and each K worker re-checks its certificate and public commitments, so a swapped file can at most cause a rejection.
- Planner-only consequences: the 512-weight saturating heuristic and the HyperLogLog sketch influence only cut placement.

### G. Documents

| Check | Status | Result |
|---|---|---|
| Appendix A rows 104–106 match the owner's words exactly | **R** | 104 "Try to split that, clear tmp"; 105 "Wait are you proving? Why? I was just asking what's the lowest ram possible for every term in init, given a rough estimate on row count and split"; 106 "Or I guess not the lowest ram but what's a reasonable ram that works, like 32 or 64". All three are sourced "User, 2026-11-22". |
| No other "User" row changed | **R** | I diffed every numbered table row in DESIGN.md. The only differences are the three appended rows and the new §10.26 machine table (its rows begin "| 16 |", "| 32 |" and "| 64 |", which a naive row parser confuses with Appendix rows). The Appendix rows are unchanged. |
| §7.3 byte-identical | **R** | Identical: 2,304 bytes from "### 7.3 Rules" to the next heading. |
| G8 subsection §10.26 says only what the artefacts support | **I/R** | The numbers I checked all match. It states plainly that 48690 has no composed proof and that the survey MiB is modeled. The gaps are the missing thread count (R2) and the 16 GB cutter wording (R4). |
| Ticking G8 | **I** | Justified. The item is titled "Estimate machine RAM", which matches the owner's rescoping in rows 105–106. It states that the whole 48690 declaration has no composed proof. One problem: the follow-up rewrite (R1) should be reverted. |

### H. Coordinator's extrapolations

Scripts: `rv/s/native.py` and `rv/s/mathlib.py`.

**H1. Native kernel time for Init.**

- **Held:** the rates and fits. I joined 48 of the 49 native rows to the census. The median is 1,827 port steps per native ms with a log-log R² of 0.989, and 7,247 rule rows per ms with R² 0.958.
- **Held:** the totals. With the full 48690 row count, Init has **416.5 M rows** (409.9 M without it) and **93.8 M port steps**.
- **Does not hold:** the arithmetic. At the stated median rates the totals give 93.8 M / 1,827 = **51.4 s** and 416.5 M / 7,247 = **57.5 s** (56.6 s with 410 M). The quoted 47–50 s corresponds to the *mean* ratios (1,912 and 8,377), not the stated medians.
- **Cross-check:** Init port time 104.1 s divided by the median port/native ratio of 1.84 gives 56.6 s.
- **Corrected figure: about 51–57 s.**
- Caveat: the 48 timed units are the largest ones (0.26–311 ms). Small units carry per-call overhead, so this is closer to a lower bound.

**H2. Mathlib port time — holds.**

- 722,128 units total 3,685.4 s, and the 58,547 Init units total 104.1 s, a ratio of **35.4**.
- Port/native ratio over the 49 timed Init units: median **1.84** (mean 1.87, range 0.14–3.07).
- Caveats:
  - Four Mathlib units hit the 1 GiB private port limit after 12–16 s (for example `AlgebraicGeometry.Proj.awayι_comp_map`), so their real cost is unknown and the total is a lower bound.
  - The top 1% of units account for 40% of the time.
  - The ratio is in port seconds, not rows or cells.

**H3. Proving model (one 64 GB, 16-core host, one proof at a time).**

Corrected inputs from G8:

- **K per batch:** about 20 s fixed plus **0.28–0.31 s/Mcell**. That is trace, prove and replay at 16 threads. The fixed part is measured up to width 8 only.
- **The coordinator's 0.2 s/Mcell is about 30% low.**
- **Link** 33 s and **first-layer J0** 49 s are **8-thread** figures (R2). The 4411 Join share is 851 s / 21 leaves = 40.5 s per leaf at 8 threads. I use Link 22–33 s and Join 27–40 s per leaf at 16 threads.
- **Fixed cost per batch:** about **70–95 s**, below the coordinator's 100 s.

Packed ordinary units (58,451):

- Singleton-padded cells total 153.6 B. Applying the unvalidated 41–70% packing factor gives **63–107 B packed cells**, so the coordinator's 100 B sits at the top of that range.
- On 64 GB the model allows about 511 M cells per batch. At 80–100% fill that is **123–261 batches**; at 100 B cells it is about 200–245.
- Cell term: 4.9–9.2 h. Fixed term: 2.4–6.7 h. **Subtotal 7–16 h.**
- This part alone is consistent with the coordinator's 13–16 h, because their low per-cell rate and high fixed cost roughly cancel.

What the coordinator omitted is the 96 oversized units:

- Under the measured 10 GiB plans they become **528–540 separate pieces** (28.2 B cells, which is 1.90 × 14.83 B source). Each piece needs its own K, Link and Join.
- At 16 threads that is about 37 s K, 22–33 s Link and 27–40 s Join, so 86–110 s per piece and **12.6–16.5 h**.
- If they were re-cut for 55 GiB K (not measured) and became about 60–100 larger pieces, this would fall to about 3–5 h.

Overheads: recording (G7 sum of `record_seconds`, 1.7 h) plus cut searches (about 1 h: survey 2,642 s, 48690 713 s, 4411 148 s) come to about 2–3 h.

**My estimate for Init:**

- **About 22–35 proof-hours, central about 30 h, or roughly 1–1.5 days end to end**, with today's 10 GiB cut plans.
- **About 12–23 h** if the oversized units are re-cut for the 64 GB budget.
- There would be about 700–800 K proofs in total, not 200–230.

Dominant assumptions, in order:

1. The packed-cell fraction, 41–70%. No packed batch of 1 B cells or more has been measured.
2. The per-piece overhead of the about 530 oversized pieces.
3. K cost for widths above 8 (batches over 134 M cells, which is 4× beyond the largest measurement).
4. Link and Join at 16 threads, and Link at about 3,000 imports. Both are unmeasured.

**Mathlib:**

- 35 × the Init estimate gives **about 750–1,250 proof-hours** with current cut plans, or 420–800 if re-cut. That is about 3–7 weeks on one machine.
- The coordinator's 400–500 is the optimistic end.
- Extra caveats:
  - The average Mathlib unit takes 2.8× more port time per unit (5.1 vs 1.8 ms), which suggests a larger oversized fraction.
  - Four units have unknown cost.
  - Recorder RAM for the largest Mathlib units is unknown, so the 32 GB verdict does not carry over.

**H4. Join arity — the figure holds, the stated reason is imprecise.**

From §10.13:

| Node | Fixed per node | Marginal per child |
|---|---:|---:|
| J0 | 2·17.8 − 28.6 = **7.0 s** | 10.8 s |
| J | 2·11.2 − 16.7 = **5.7 s** | 5.5 s |

The claim "each proof is verified in-circuit exactly once whatever the arity" is true per proof. But a binary tree over n leaves has about n − 1 internal join proofs, and each of those is *also* verified once by its parent. That gives about 2n verifications, against n for a flat n-ary node.

The saving per batch is therefore one internal-proof verification (about 5.5 s) plus one node's fixed cost (about 6–7 s), so **about 11–13 s of prover time**. Using 4411 whole-worker times (J0 binary 48.5 s against unary 33.8 s, so a fixed part of about 19 s), it is **about 20–25 s**.

So "10–20 s per batch of about 100 s" roughly holds. It assumes the per-child marginal cost stays linear at large arity, which is unmeasured: a wide J0 crosses power-of-two heights, and the 2^19 final-query ceiling is already reached.

## Not verified

- The K, Link and Join peak memory and timings of the 4411 pipeline (I did not re-run them). I only inspected the archived records.
- Replays of survey plan pieces: the pieces are not on disk.
- The six row pins: not run, though the recorder crates are unchanged.
- Key regeneration at `07ea7b7`: not run, though the key-generating crates are unchanged.
- That K, Link and Join accept the 95 unproved 48690 pieces: this cannot be checked without proving.
- The 48690 recording itself (re-running it needs about 17 GiB and the census-metrics build). I checked only the archived peak values and the raw log.
- The strict closure (`discharge.py`) inputs beyond what the strict verifier itself checks.
