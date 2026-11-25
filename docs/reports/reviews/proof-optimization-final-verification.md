# Final verification of `proof-optimization-sources` at 0721266

## Overall verdict

The branch can be opened as a pull request. I found no correctness or soundness problem. After `e4aa96f` the circuit has not changed. All eight regenerated PK/VK files and the key record are byte-identical to the committed records. The merge keeps everything `origin/main` changed and brings back nothing main deleted. The release workspace suite passed: 513 passed, 0 failed, 7 ignored. Trace digests reproduce at 1, 8 and 16 threads. A native proof verifies under a portable verifier I built. The mutation sweep fails when an allow-list entry is removed and when a real freedom is planted.

I got only one quiet repetition each for 3679 and PhaseA, and none for 3949 (item F). The other worktree kept the one-minute load between 23 and 97 for most of the session; a 25-minute bounded wait never saw load below 2, and a later 5-minute window allowed just two runs. Those two runs agree with the headline: 3679 took 8.20 s against about 7.7–8.1 s, and PhaseA took 37.50 s against 37–38 s. The 3949 figure of about 22 s is unconfirmed by me, and three-run comparisons were not possible. I checked the report's arithmetic separately.

Nothing has to be fixed before opening the PR. The owner should look at the DESIGN.md wording points (H1–H4) before merging. These are the Appendix A preamble and the attribution of row 105, the shortened Appendix E row, one rationale mismatch, and some operational detail that the code already shows.

## A. Circuit unchanged since review: PASS

- I regenerated keys at HEAD with `cargo run --release -p vlean-join --example keys`. Its output is **byte-identical** to `docs/reports/proof-optimization/kernel-keys.json` (`cmp` clean). That covers the pins, inventories, security bits, `K_bus_count` 151 and cached rows.
- I serialized keys with `docs/reports/init-row-census/g7/key-bytes.rs`, copied temporarily as an untracked example and then deleted. All 8 files match the "after" size and SHA-256 in `kernel-key-files.json`:
  - K.pk 2,367,744 `f4e8cedc…`
  - K.vk 2,364,741 `dad7f5ea…`
  - L.pk 621,290 `556a3dfb…`
  - L.vk 620,125 `47958d68…`
  - J0.pk 549,794
  - J0.vk 548,673
  - J.pk 549,142
  - J.vk 548,021
- `judgment_boundary_production_key_pins` reads its pins directly from `kernel-keys.json`, and it passed. Since `e4aa96f` that file gained only the `K_bus_count` line; no pin changed.
- `git diff e4aa96f HEAD` over vlean-circuit/spike/link/join/hash/verify, excluding tests. Every non-comment hunk is prover-side:
  - `crates/vlean-circuit/src/witness.rs`: bulk padding rows; parallel `table_trace`; an incremental `refresh` of lookup counts that recounts in full when a table already existed.
  - `crates/vlean-spike/src/interactions.rs`: FxHash; `eval_node` refactor; DAG pruning to the interaction roots; parallel `collect_lookups` / `count_table`; `messages_on_bus` sorted by canonical limbs; provider assignment on the pruned DAG.
  - Everything else is comment or blank-line removal from main's merge (air/group.rs, lib.rs, kernel/airs.rs, vlean-hash, link/join), plus a comment in `vectors/make_cases.py`.
  - None of it touches `Spec`, the AIRs, buses or key generation.
- Independent inventory (`vlean-circuit --example inventory`):
  - `expression-2`: 156 columns, 39 interactions, 79 constraints.
  - `group-natural-product`: 643 interactions.

## B. Merge correctness: PASS

- Merge `4672de4` (parents `dc86b47`, `2710d85`). Its remerge-diff shows four conflicts, all resolved correctly:
  - `crates/vlean-import/src/lib.rs`: main's banner comment dropped, the branch's `Clone` derive kept.
  - `crates/vlean-spike/src/interactions.rs`: main's doc comment dropped, `FxHashMap` kept.
  - `ROADMAP.md`: deleted, and absent at HEAD.
  - `DESIGN.md`: main's trimmed version taken.
- No resurrection:
  - No code comment line added by the branch existed at `79c9f3f` and was deleted by main (scripted check over every file the branch changed).
  - DESIGN.md has exactly the same heading list as `origin/main`.
  - `ROADMAP.md` is absent; nothing outside the archived `docs/reports` reviews refers to it.
- Nothing lost:
  - Every line main added to a file both sides touched is present at HEAD, except DESIGN.md lines the branch deliberately updated (224→225 AIRs, 948→643, the K budget row, Appendix E references). Those are listed under H.
  - `git diff origin/main...HEAD --stat`: 78 files, +6,785/−416. No file is deleted relative to main.

## C. Tests: PASS

`CARGO_PROFILE_RELEASE_DEBUG=0 RAYON_NUM_THREADS=16 RUST_TEST_THREADS=2 cargo test --locked --release --workspace` gave **54 targets: 513 passed, 0 failed, 7 ignored**. It took 21 min 48 s on a heavily loaded machine.

The seven ignored tests and their reasons:
- `judgment_piece_proof` ("production kernel proofs")
- `g7_count_only_surrogate_histogram` and `g7_replayed_rule_counts` ("requires the pinned Init export")
- `measure_link` ("requires an emitted Init certificate and its real_fit K proof")
- `judgment_split_e2e` ("production split K, Link, Join and Rearrange proofs")
- `rank_wraparound_cycle_needs_the_width_check` ("builds and proves a cycle of about 2·p/1024 rows")
- `pinned_init_address_and_info` ("requires the pinned Init export")

The key pin test, the mutation sweep and `huge_page_hint_follows_worker_size_and_respects_the_caller` all pass. The report's last count was 512; HEAD has one more test, the huge-page test from `159c27e`.

## D. Mutation sweep can fail: PASS

Each edit was reverted with `git checkout`.

1. **Allow-list entry removed.** I changed `("APP", 140 | 141)` to `("APP", 140)`. The sweep fails with `bus balance for APP row 7 column 141 set to 1006632962`, which names the removed cell.
2. **Booleanity of `choose` removed** in `Spec::maximum` (`crates/vlean-circuit/src/air.rs:630`). Three tests fail:
   - The sweep: `bus balance for APP row 7 column 147 set to 2`. This is a tie row, where a non-boolean choice leaves the product at zero.
   - `bounded_maximum_rejects_wrong_selection_product_and_limbs`, at keys (31,31), cell 4.
   - `shared_binary_store_gadgets_reject_bad_cells_for_each_kind`, whose constraint-count pin goes from 79 to 76.
   - Note: both functional tests catch this freedom only at ties. Away from a tie, a single-cell change of `choose` is rejected by the product equation whether or not booleanity holds. Ties are present in the fixtures, so the guard works.
3. **12-bit lookup of the high limb removed** in `Spec::range`. 31 circuit tests fail, among them:
   - `range_limbs_reject_out_of_table_values_even_with_a_consistent_split`, the targeted test;
   - judgment-boundary, Nat, nested and quotient negatives;
   - `malformed_witnesses_are_rejected_in_debug_and_cpu_proving`.
   - The sweep also fails, but only incidentally: `mutation_sweep.rs:197` unwraps a missing "busy" Range12 row. A single-cell sweep cannot detect this freedom by design, because lowering the limb needs at least two cells to change together. The guard is the targeted range test plus the key pins. This is not a finding; it is simply not what the sweep covers.

## E. Reproducible traces: PASS

`target/release/examples/trace_bytes` (current build), each run in a 10 GiB zero-swap scope:
- **3679**: `e34d6dc9dbedbfc1cce92db1db0796f50117b009d4d812bc20e39b7393304606` at 1, 8 and 16 threads, twice each (6/6).
- **3949**: `dae97b238afe2a14dba1ff4db5bc3f71255c6138801a9e943f85c66b6cc452cf` at 1, 8 and 16 threads, twice each (6/6). This equals the report's recorded value.
- The import and export commitments on stderr match `kernel-public-values.tsv` for both units.

## F. Timings: PARTIAL (one quiet run for 3679 and PhaseA, none for 3949); cross-build verification PASS

- **Timings.** A driver (`scratchpad/timing.sh`) starts a run only when the one-minute load is below 2, and samples for foreign heavy processes while the run is going. Its first pass waited 1,500 s and skipped everything: load stayed between 23 and 97 from the other worktree's `vlean-plan` workers and `cargo` builds. A second pass with a 300 s deadline got two clean runs, with no foreign heavy samples:
  - **3679**, `prove.sh` with `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` (the policy for its 4,180 MiB estimate): **8.20 s**, peak RSS 2,303,092 KiB. Inside that, the prove call took 7.19 s and trace generation 0.629 s. Headline: 7.77, 7.69, 8.07 and 7.73 s; 2,302,560–2,306,232 KiB.
  - **PhaseA two batches**, `phase.sh` with the variable unset (policy): plan 0.21 + run 35.45 + verify 1.84 = **37.50 s**, peak RSS 4,192,808 KiB. Headline: 37.63, 37.51, 36.82 and 38.03 s. The verifier output equals that of the earlier PhaseA run.
  - **3949 with the hint off:** not taken, because load stayed above 2.

  These are single repetitions, not the requested three, so they confirm the headline's order of magnitude rather than a three-run mean.

  On the pipeline policy for 3949: the retained piece's estimate of 11,085 MiB is above 8,704, so the policy itself runs it plain. "Policy" and `GLIBC_TUNABLES=''` are the same configuration for that input.
- **Report arithmetic** (checked; all consistent):
  - Baseline means are 27.37 s and 117.98 s. Headline native means are 7.84 s and 37.32 s, ratios of 3.49× and 3.16×.
  - Percentages: worker-default changes −18.2/−17.4/−16.4/−12.8/+22.0%; link/join/final −11.0/−14.7/−21.1%; 3949 hint +24.3%; Phase D −17.7/−17.1%; THP −19.6/−16.8%; mimalloc −14/−16% with +8.3% RSS; four-batch −16.7%.
  - Estimates: 4,006/5,672/7,874/8,924/11,113 MiB; 17,908 MiB for the retained 3949; 65,573,449 cells for 8,704 MiB; 79,953,920 cells for 10,240 MiB.
- **Cross-build verification.** No portable binary existed under `target/`, so I built one: `RUSTFLAGS='' CARGO_TARGET_DIR=<scratchpad>/portable cargo build --release -p vlean-verify`, about 667 MB. Its disassembly has 123 `ymm` references against 78,928 in the native build, which confirms that `RUSTFLAGS=''` overrides `.cargo/config.toml`. A native `phase.sh` publication was verified by it, and the output was byte-identical (`cmp`) to the native verifier's `verify.log`, with the expected root. That run took 62.7 s under contention and is not a timing.

## G. Huge-page policy: PASS (one conservative design point)

`request_huge_pages` (`crates/vlean-plan/src/pipeline.rs:654-667`) and its call at line 698:
- Any caller `GLIBC_TUNABLES`, including `""`, disables the hint (`is_none()`).
- Link, join and final always get the hint; certificate jobs never do.
- Kernel workers get it for `Some(1..=8704)` only. The test covers 8,703, 8,704, 8,705, 0, `None`, the recursive kinds, the certificate kinds, and the `""` and `hugetlb=0` overrides.
- Kernel job `i` indexes `plan.batches[i]`, so the right batch estimate is used.

The threshold follows the data. The padded-cell model gives 8,704 MiB = 65.57M cells, below the last measured gain (67.63M cells, 8,924 MiB) and the first loss (88.13M, 11,113 MiB).

On the quantity compared:
- **Cut pieces:** correct. `pieces.rs:299` sets `estimate_mib = padded_mib(actual padded cells)`, the quantity the threshold was derived from. Recorded plans start at 0 and are refined into such pieces.
- **Ordinary batches:** the estimate is the rule-and-expression model `1M + 160·rows + 256·exprs` cells × 112 B (`select.rs:104`). That model was calibrated on the old layout and now overshoots the cell-based estimate by about 4–15% on the measured units (4,180 vs 4,006 up to 10,474 vs 8,924). The comparison is conservative: an ordinary batch of about 52–66M actual cells forgoes a measured gain, as 22756 and 57896 do. It can never turn on the hint in the measured loss region. The report says this; behaviour is safe and only leaves performance unused. Optional improvement: compare ordinary kernels against the padded-cell estimate when the certificate worker knows the cells, or fold this into the refit of open question 19.

## H. Documentation

`DESIGN.md` (every hunk of `git diff origin/main HEAD`):
- **Numbers checked:**
  - Inventory, buses, cached rows and pins all agree with `kernel-keys.json` and with the code: 225 AIRs (8.12, 10.2, the stack table); 151 buses; 22,495 / 9,206 / 10,268; `expression-2` 156 columns and 39 slots.
  - Link table: 126,993 rows padded to 131,072. L row 2,668 constraints and 25,168 rows. Largest K width, interactions and constraints 646 / 643 / 644.
  - Security bits: K 100.089831, L 100.011720, J0/J 100.107973.
  - Height limit: floor((p−1)/643) gives 2^21 for `group-natural-product`.
  - Range12 description matches `RangeAir` (first 0, +1 per row, last 4095; the height bound forces exactly 4,096 rows). The `maximum` algebra matches `air.rs:628-635`. The arity/tag table matches `store.rs:141-146`.
  - The planner cutoff of 79,953,920 cells is correct.
- **Section references:** all resolve (§8.4, §11.7, 10.15, 10.17, question 17–19, decision 49, decision 105, Appendix E). All four report anchors exist. No ROADMAP reference.
- **Appendix A:** all 45 "User" rows and every other existing row are byte-identical to `origin/main`; no row was renumbered. No dates, step labels or run tables were added.
- **Rows 104 and 105:** both state the decision and one reason. Row 105 adds "Decision 49 reserves separate slots for each selector-group member", which explains why the sharing does not conflict with 49. That is acceptable.

Findings:
- **H1 (minor, owner decision).** `DESIGN.md:3490-3494`: the decision-log preamble is rewritten. Main's sentence "The others are drafting choices and can be revisited without that care." is replaced by a definition of "Coordinator" and of recorded owner approval. Row 105 (`DESIGN.md:3559`) then records "The owner approved …" under "By: Coordinator". That is "who approved what" text, and it gives a cold reader a third category beside User and Draft. Either mark the row as the owner's decision or drop the approval clause. Either way, restoring main's preamble sentence would keep the rules simple. (The report, line 260, says this attribution was requested, so this is the owner's call.)
- **H2 (minor).** `DESIGN.md:3768` (Appendix E): main's row "Bit widths of identifiers, ranks, fv-levels, and universe-parameter indices | parameters; circuit paths have 0 to 256 levels (section 7.1)" became "Bit widths in future kernel profiles | The production key uses the 28-bit checks of section 11.7." The fact about circuit paths (0 to 256 levels) is lost. The Status column now holds a statement rather than a status, in an appendix whose items are "open on purpose". Restore the path-length clause and give a status such as "open; production key fixed at 28 bits (§11.7)".
- **H3 (minor).** `DESIGN.md:945-946` says product-step keeps the two-branch maximum "because its operands can reach 2^28". Question 17 (`DESIGN.md:3474-3477`) says the single-check form tests the same field difference even at that boundary, so the bound is not actually a soundness reason. Say in §8.4 that the two-branch form is kept to avoid a key change, and point to question 17.
- **H4 (minor, owner's rule).** `DESIGN.md:2456-2474` (10.10) adds operational detail that the code shows directly: the 8,704 MiB constant, the `VLEAN_WORKER_SLICE` admission behaviour, and the retry of shared certificate failures. The non-obvious parts are the native/portable verification claim (true; checked in F), the source of join byte variation and canonical lookup order. Those earn a place; the rest could be cut to one sentence plus the report link.

`docs/reports/proof-optimization/README.md`:
- Its tables agree with each other: the headline rows match the end-to-end and scheduler tables; the means and percentages are recomputed under F.
- It does not reference ROADMAP or design section numbers other than §10.17, which exists. Every relative link resolves.
- Minor: it reports four different "final" suite totals (500/7, 506/7, 511/7, 512/7) in chronological sections. HEAD gives 513/7. A one-line pointer to the latest result would help a cold reader.
- I could not check it against my own timings (F).

`README.md`: the build note is accurate. `.cargo/config.toml` sets `target-cpu=native` for every build, and `RUSTFLAGS=''` builds portable binaries (verified by disassembly and a successful portable build). It might add that native binaries can fail with illegal-instruction errors on other CPUs.

## I. Hygiene: PASS

- 72 non-merge commits plus merge `4672de4`. Every subject is a single imperative line; no commit has a body or any trailer (no Co-Authored-By, "Generated with" or session lines).
- No file added by the branch exceeds 200 KB. The largest added are `kernel-keys.json` and `docs/reports/proof-optimization/README.md`. DESIGN.md (276 KB) pre-exists. There are no logs, binaries or scratch outputs; added files are reports, reviews, harness scripts, tests and `.cargo/config.toml`. `Cargo.toml` of vlean-plan registers `trace_bytes` as an example from `docs/reports/`, which is deliberate.

## J. Proving-time estimate for Init: 9–18 h is roughly supported; I'd say 9–20 h, central about 13–14 h

Checked against `dc86b47:DESIGN.md` §10.26 and this branch's measurements:
- **K model.**
  - From 3679 (30.2M old cells, 7.8 s) and 3949 (130.46M old cells, 20.5–26.4 s), the slope is 0.127–0.186 s per million old cells with 4.0–2.2 s fixed. "3–5 s + 0.13–0.19 s/M" is fair.
  - Sanity check: the old model gives 28.5 s for 3679 against the measured generic 27.4 s.
- **Link + join.** 22–33 + 27–40 = 49–73 s, divided by 3.1–3.3 (118 → 37.3 s on PhaseA), gives 15–24 s. OK.
  - Caveat: PhaseA links are tiny. The archived figures came from 4411 links with 339–1,211 interface entries at 8 threads. Large-interface link and join time at 16 threads is still unmeasured on this branch.
- **Memory.**
  - 3949 now peaks at 7.96 GiB, which is 65.5 B per old cell against a measured 114 B per old cell before: −43%. "40–48%" is fair.
  - But 25 GiB with a 1,700 MiB reserve then holds 373–430M old cells, which is **73–84%** of what 55 GiB held (511M), not 100%. Ordinary batches therefore come to about 146–357, not 140–330.
  - This also requires refitting the planner's 112 B/cell and rule/expression model (open question 19). As committed, the planner would pack 25 GiB batches at the old density (about 224M old cells), giving about 280–600 batches.
- **Ordinary time.**
  - Total ordinary work, recovered from the archived 7–16 h, is about 50–107G old cells.
  - With the planner refitted: 146 × 19 s + 50G × 0.13 = 2.6 h, up to 357 × 29 s + 107G × 0.19 = 8.5 h.
  - Without the refit: 3.3–10.5 h.
- **Oversized pieces** (same 528–540 pieces, about 61M old cells each): 528 × (19 + 7.9) to 540 × (29 + 11.6) gives **3.9–6.1 h**. OK.
- **Recording and cut search:** 1.5–3 h, plausible given the native recorder speed-up.
- **Totals:**
  - With refit: 8.0–17.6 h.
  - Without refit: 8.7–19.6 h.
  - The coordinator's 9–18 h (central 13) is within about 2 h at the top. It is slightly optimistic only because of the batch-capacity step, and the small per-batch overhead mutes that.
- **Largest risk.** The linear extrapolation of K time and memory to ordinary batches of about 250–290M new-layout cells, about 3× beyond the largest timed new-layout proof (88.1M). The slope also comes from just two units with different table mixes; 22756 vs 39199 shows that table mix matters. Next come unmeasured large-interface link/join at 16 threads and the unrefitted planner.

## Findings ranked by severity

None is blocking.
1. **Partly verified (process).** Single quiet runs match the headline: 3679 took 8.20 s and PhaseA 37.50 s. The 3949 figure of about 22 s and all three-run comparisons were not reproduced because no longer quiet window came. Rerun on an idle host if the PR description quotes them as independently verified.
2. **Minor, `DESIGN.md:3490-3494, 3559`** (H1): the decision-log preamble is rewritten and row 105's "owner approved" sits under "Coordinator". The owner should confirm or simplify.
3. **Minor, `DESIGN.md:3768`** (H2): the Appendix E row lost "circuit paths have 0 to 256 levels (section 7.1)", and its status column no longer states a status.
4. **Minor, `DESIGN.md:945-946` vs `3474-3477`** (H3): the product-step rationale contradicts question 17.
5. **Minor, `DESIGN.md:2456-2474`** (H4): code-evident operational detail in 10.10.
6. **Minor, `crates/vlean-plan/src/pipeline.rs:700`** (G): ordinary kernels compare the old-layout rule/expression estimate with a threshold derived from cells. This is safe but conservative; consider the cell estimate or a refit.
7. **Nit, `docs/reports/proof-optimization/README.md`:** several "final" suite totals; the latest (512) is one behind HEAD (513).
8. **Nit, estimate (J):** the batch-capacity step is overstated (0.73–0.84×, not 1×) and assumes a planner refit that does not exist yet.

## Not checked

- Quiet-machine timings for 3949, and the second and third repetitions for 3679 and PhaseA (item F).
- The PhaseA run with the hint applied per worker: I did not inspect worker environments.
- The reverse cross-check (portable prover, native verifier), since I built only a portable verifier.
- The 48-row four-batch fixture and the paired scheduler.
- The review archives' content.

Final `git status --short` is empty. Temporary edits to `mutation_sweep.rs` and `air.rs` were reverted, and the temporary key-bytes example was removed. The disposable outputs are under the scratchpad (`portable/`, `keys/`, `xphase/`, `timing/`).
