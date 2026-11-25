# Independent verification of proof-optimization step 1 (`79c9f3f..398f744`)

Checkout: `/root/.t3/worktrees/vlean/verify-opt-step1` at `398f744`, nothing committed, working tree clean. My outputs are under its `target/bench/` (benchmarks) and `target/v/` (logs, keys, row dumps, scratch tools). Builds: native, which is the repo default from `.cargo/config.toml`, in `target/release`, and generic (`RUSTFLAGS=''`) in `target/portable/release`. The `ymm` instruction count shows the two builds really differ: `census_prove` has 64,283 in the native build and 1,990 in the generic one. I ran one heavy job at a time.

## Verdicts per claim

| # | Claim | Verdict |
|---|---|---|
| 0 | Generic baseline 27.39/27.34 s, PhaseA 122.00/113.95 s at 79c9f3f | **Not rerun at 79c9f3f.** Generic at 398f744: unit 29.70/29.85 s, PhaseA 119.38/117.89 s. This is consistent with the claim plus item 4's reported ~4% unit slowdown. |
| 1 | Native 13.67/13.74 s and 51.68/54.23 s; 8 key hashes; cross-verification | **Confirmed, with different numbers.** At 398f744 native unit is 14.30/14.67 s (plus 14.06/14.09/14.59 in the THP session) and PhaseA is 54.11/54.20 s. The generic/native ratio is 2.06x (claimed 2.0x). All 8 PK/VK files match `keys.json` in size and SHA-256 from both builds, and the native and generic key files are byte-identical. Each verifier accepted both of the other build's publications, with `verify.log` byte-identical. |
| 1b | Rejections of LTO, codegen-units, jemalloc, mimalloc and THP | They follow from the recorded numbers and thresholds. **THP did not reproduce** (see finding 1). |
| 2 | Fresh J0 13.54/12.63 s → 11.23/10.47 s; final check and verifier derive own keys | **Confirmed.** On the same child files I measured 12.83/13.87 s before and 11.37/11.42 s after, with builds of `dafe36a` and `dab8f7b`. The trust boundary is intact (section B). |
| 3 | Trace bytes differ between identical runs | **Confirmed.** The only difference is row order inside three tables; public values are equal (section E). |
| 4 | Unit 3679 peak RSS down 47.3 MiB | **Consistent; I measured only the after side.** Five runs at 398f744 peaked at 3,639,512–3,640,760 KiB, matching the claimed 3,639,408. I did not rerun the 3,687,856 "before". |
| 5 | Recording 14.06/13.47 s → 11.87/11.68 s, SHA unchanged | **Confirmed, with a smaller gain.** Native `6340df2` vs `398f744`, interleaved: 13.69/13.76 s → 12.02/12.60 s (about 10%, against the claimed 15%). Peak RSS went from 702,920/702,940 to 719,704/719,524 KiB. All certificates had SHA-256 `04006c61…8d04b5`, byte-identical to the retained `3679.bin`. The two PhaseA certificates match the README's SHA-256 values, and the native and generic runs produced the same files (`diff -qr`). |
| T | Workspace tests 500/0/7 | **Confirmed.** 500 passed, 0 failed, 7 ignored, 822.56 s, max RSS 4,674,448 KiB. |

The 7 ignored tests and their reasons:
- `g7_replayed_rule_counts` and `g7_count_only_surrogate_histogram`: "requires the pinned Init export".
- `pinned_init_address_and_info`: "requires the pinned Init export".
- `measure_link`: "requires an emitted Init certificate and its real_fit K proof".
- `judgment_piece_proof`: "production kernel proofs".
- `judgment_split_e2e`: "production split K, Link, Join and Rearrange proofs".
- `rank_wraparound_cycle_needs_the_width_check`: "builds and proves a cycle of about 2 * p / 1024 rows".

All are explicit `#[ignore]`, as the README says.

## A. Scope

No AIR, constraint, interaction, public value, proof parameter, VK or key pin changed. Evidence:
- the key bytes match the G8 record;
- verifier output is identical across builds;
- K public values are identical across runs (section E).

Per hunk:

- `.cargo/config.toml`: build flag only; it also changes how `vlean-verify` is built (see G).
- `vlean-circuit/src/lib.rs` (`traces`/`traces_owned`/`traces_from`, `Cow`): producer only. `validate_widths` and the `reference_only` check still run first. The borrowed path clones exactly as `witness::build` did before.
- `vlean-circuit/src/witness.rs`: `build`/`build_with` became `#[cfg(test)]`, and `build_with_owned` takes the certificate by value. Same body. Producer only.
- `vlean-spike/src/kernel/circuit.rs` (`proving_ctx_owned`, `prove_owned`): moves instead of cloning. The public `proving_ctx`/`prove` keep their signatures. Producer only.
- `vlean-plan/examples/census_prove.rs`: benchmark example only. It still verifies the proof and compares both commitments.
- `vlean-join/src/lib.rs` and `trace.rs` (`producer_child_pins`, `child_vk` made pub): producer-side cache. The verifying use is analysed in B.
- `vlean-plan/src/pipeline.rs`:
  - J children are decoded with `child_vk` instead of a recomputed VK. The VKs are identical by construction: `first.child` is the `LinkProver` VK from `generate_keys`, `recursive.child` is `first.pk.get_vk()`, and `self_child` is the fixed-point-checked `recursive.pk.get_vk()`.
  - The kernel worker now uses `traces_owned` and `prove_owned`.
  - There is a new `certificates` stage and `uses_plan_memory`. These are producer scheduling changes, not covered by the "importer" description (see finding 2).
- `vlean-plan/src/select.rs` (`Source::new` uses `load_with_import`): producer only.
- `vlean-import/src/lib.rs`:
  - `Clone` derives.
  - `line` split into `line` plus `parsed_line`.
  - The `unknown line` excerpt uses `chars().take(80)` instead of `&text[..80]`. The old slice could panic on a UTF-8 boundary, so this is a small robustness fix.
  - Shared library, but no verifying binary depends on it (section C).
- `vlean-trace/src/env.rs` (`load_with_import`, `load_inner`) and `bin/vlean-certify.rs`: producer only.

## B. Key-reuse trust boundary

- `producer_child_pins[flag]` is written only in `JoinKey::proving_ctx` (`crates/vlean-join/src/trace.rs:161`). The value is `vk.pre_hash` plus `generator(&self.sub).commit_child_vk(&engine, vk).commitment`, where `vk = self.child_vk(flag)` is the key's own locally generated child VK and `engine` is built from `self.pk.params`. This is the same computation `child_pin` performs. No proof bytes, public values or files feed the value: the child's `flag` only selects the slot, and `child_vk(flag)` has already rejected any flag outside {0,1,2} and any wrong layer, so the index cannot go out of range. The write happens after the children are STARK-verified.
- The value is read only by `child_pin` (`trace.rs:121-130`). Its sole caller is `generated_pins` (`lib.rs:272`), which is used by `expected_keys` and `verify_root`. When the cache is filled, `verify_root` compares the produced proof with a pin that came from the same local derivation, computed earlier in the same process. It never compares the proof with itself or with producer-supplied data.
- Only the J worker calls `proving_ctx` (`crates/vlean-plan/src/pipeline.rs:478`). Its post-proof `check` is the only `verify_root` that can see a cached pin.
- Final publication (`crates/vlean-plan/src/publication.rs:147`) and `vlean-verify` (`crates/vlean-verify/src/lib.rs:209`) call `vlean_join::generate_keys()` fresh and never call `proving_ctx`, so their pins are derived from scratch.
- `vlean-verify` depends on vlean-circuit, vlean-spike, vlean-join, vlean-link, vlean-hash and vlean-cert (`cargo tree -e normal`). It does not depend on vlean-import or vlean-trace.

## C. Importer change (commit 5)

**Users.** `load_with_import` is used by `vlean-certify` and by `vlean_plan::select::Source::new`, which serves the plan, certificate, `certificates` and `piece-certificates` workers and the tests. Both are producers.
- `vlean-verify` reads the export with its own parser (`crates/vlean-verify/src/export.rs:131`, `Export::read`), which is unchanged. It uses vlean-import only as a dev-dependency, in tests.
- Other `Import::read`/`env::load` users are unchanged and still take the two-pass path: `vlean-coverage`, examples, and tests in join/circuit/trace.

**Code reading.**
- Parsing is the same `serde_json::from_str::<Line>` (`parse_line`).
- `Import.lines` is incremented per raw line, including blank lines, just as `Import::read` did.
- Blank lines are skipped identically.
- Import sees each line before env does, through a deep `Clone`.
- There is no post-loop step in `Import::read` that the new path skips.

**Run.** I wrote a scratch tool, now in `target/v/verify_cmp_load.rs`. It compares the old path (`Import::read` + `env::load`, both still in the tree) with `load_with_import` by hashing the Debug output of every public Import table, the sorted `by_name`, all decl name digests, `lines`, the three counters, and env names, prims (with `nat_ops` sorted), `types_with_mdata`, `consts` and decls.
- **Equal** on all 14 `tests/lean/*.ndjson` files and on the pinned 348 MB export: 6,495,296 lines, 27 s for both paths.
- My first run reported 4 mismatches. They were my tool hashing `Prims::nat_ops`, a `HashMap`, in iteration order, not a loader difference.
- Malformed inputs: bad JSON, unknown record, unknown record with multibyte text, wrong format version, name without `str`/`num`, name missing `str`, duplicate name index, duplicate expression index, forward expression reference, CRLF, blank and whitespace lines, extra field, missing meta. Each one gave the same Ok/Err result on both paths with the same data, or panicked at the same `vlean-import` site (`lib.rs:542`, `lib.rs:578`) on both.
- **One divergence in the rejection mode** (finding 3): a file that the old path rejects with an `Err` now panics. Both versions still reject.

## D. Rerun numbers (16 threads, scripts as checked in)

| Build @398f744 | unit s | unit peak KiB | record s | PhaseA s | PhaseA peak KiB |
|---|---|---|---|---|---|
| native | 14.30, 14.67 | 3,639,976 / 3,639,532 | 12.25, 12.54 | 54.11, 54.20 | 4,175,676 |
| generic | 29.70, 29.85 | 3,638,848 / 3,644,660 | 14.81, 14.60 | 119.38, 117.89 | 4,179,056 |

Native PhaseA is 2–3% above the README's latest values (52.96/52.35 s), which is near the noise level. All four `verify.log` files are identical: root `[1141441636,…]`, unconditional, theorem `useAxiom`.

## E. Trace nondeterminism (item 3)

**Reproduced.** I ran the checked-in `trace_bytes.rs` twice on 3679 at 398f744 and got `5bd7bbdb…` and then `83350f3b…`.

**Source.**
- `LookupCounts = HashMap<(BusIndex, Vec<F>), F>` uses std `RandomState` (`crates/vlean-spike/src/interactions.rs:32`).
- `messages_on_bus` collects its keys in iteration order (`interactions.rs:133-139`).
- In `crates/vlean-circuit/src/witness.rs:1337-1348`, those request lists drive `scopes` (`:1110`), `unions` (`:1137`) and `subsets` (`:1147`), which append rows in the given order.
- `poseidon_trace` sorts and dedups its inputs (`:1283-1284`), so the Compress table is not affected.

**Only row order changes.** My row tool (`target/v/verify_trace_rows.rs`) hashes each AIR's rows in order and sorted, plus its public values. Two runs each on 3679, 3949 and both PhaseA certificates differ only in the ordered hash of `abstraction-scope` (AIR 12), `axiom-union` (AIR 16) and `axiom-subset` (AIR 17). The sorted multisets and all public values are identical. This is also what the code implies: the `seen` sets make the emitted row sets independent of order, and union requests are unique map keys.

**Reach.** The order changes trace commitments, so K proof bytes and every downstream proof and `final.proof` differ between runs. Public values, roots and verifier output do not change. Separately, J0 proofs rebuilt from identical link files were also all different (4 runs, plus the 2 pipeline runs). That points to nondeterminism in join proving as well; I did not establish its cause.

## F. Rejected variants

From the recorded numbers, with native means of 13.705 s for the unit and 52.955 s for PhaseA:
- **LTO, CGU1, LTO+CGU1, jemalloc:** no unit gain of 3% or more. The rejections follow the rule.
- **mimalloc:** −14% on the unit, −16% on PhaseA, but unit peak +8.3% against the 5% limit. The rejection follows the rule. It is worth a deliberate decision, because the extra 300 MiB on K is small against the 10 GiB scope and PhaseA peak RSS fell.
- **THP:** the recorded three-run unit mean is 13.71 s, so it is rejected by the rule. That result is driven by one 17.57 s run.

**My THP rerun** (native, `GLIBC_TUNABLES=glibc.malloc.hugetlb=1`, THP `madvise`, interleaved with plain native):

| | unit s (3 runs) | mean | unit peak KiB | PhaseA s (2 runs) | PhaseA peak KiB |
|---|---|---|---|---|---|
| THP | 11.84, 11.13, 11.79 | 11.59 | 3,646,556 | 43.98, 44.25 | 4,188,756 |
| plain native | 14.06, 14.09, 14.59 | 14.25 | 3,640,760 | 54.11, 54.20 (from D) | 4,175,676 |

THP is about 19% faster on both workloads, with RSS up 0.2% on the unit and 0.3% on PhaseA. That passes both thresholds, so the rejection should be revisited (finding 1).

## G. Documentation and hygiene

- **Commit messages:** six single-line imperative subjects in the style of the log, with no trailers.
- **`.cargo/config.toml`:** documented in the top-level `README.md`, including that `vlean-verify` built this way must run on CPUs with the same features, and with a portable build command. The DESIGN §10.27 and ROADMAP text agree with the evidence, with these exceptions:
  - the THP sentence ("missed the 3% speed threshold") does not hold up on rerun;
  - DESIGN omits that THP gained 14% on PhaseA in the original data; the README mentions it.
- **Unrelated changes:** none, other than the scheduler restructuring inside commit 5 (finding 2).

## Findings, ranked

1. **Medium (decision and evidence): the THP rejection rests on one outlier and did not reproduce.**
   - Where: `docs/reports/proof-optimization/README.md`, build comparison table, row "glibc THP", and `DESIGN.md` §10.27, the sentence listing the rejected settings.
   - What: the recorded rejection depends on a single 17.57 s unit run. My three fresh runs give 11.59 s against 14.25 s for plain native, and PhaseA 44.1 s against 54.2 s, with RSS +0.2%.
   - Change: run more repetitions and re-decide. If adopted, note that it needs the environment variable, or an equivalent, in the workers' environment. Until then, the README/DESIGN wording "missed the 3% threshold" should say the result was noisy and not reproduced.
2. **Low–medium (scope and robustness): commit 5 also changes scheduling.**
   - Where: `crates/vlean-plan/src/pipeline.rs:612-617` and `:661-678`.
   - What: multi-batch plans without pieces now record all ordinary certificates in one `certificates` worker under one plan-budget cgroup. The source stays resident across batches (745 MiB vs 498 MiB on the full export, per the README), and allocator retention accumulates across batches. A plan whose batches each fit the budget in fresh processes can now fail where it used to pass. On failure, the per-batch recovery hint (`memory_recovery`) is replaced by a generic message (`:595-597`). Not a soundness issue.
   - Change: either document it as a scheduling change with its memory trade-off, or keep one process per batch when the budget is tight.
3. **Low (rejection mode): a malformed export can now panic where it used to return an error.**
   - Where: `crates/vlean-trace/src/env.rs:289-304`.
   - What: the loader now interleaves the importer with the environment builder. For a file with a forward level reference (`{"il":7,"succ":99}`) followed by a line the importer rejects, the old path returned `Format(0,"unknown line…")`. The new path panics at `env.rs:304` (`lv[99]`) before reaching the bad line. Both reject, and only producers are affected.
   - Change: none required. Optionally make `env::load` bounds-check references.
4. **Low (numbers):**
   - The item 5 recording gain measured 10%, not 15%.
   - Native PhaseA at the final commit is 54.1/54.2 s against the README's 52.96/52.35 s.
   - Item 4 makes the unit slower (14.3/14.7 s) for 47 MiB less RSS. That trade is stated honestly, but the top-line native K figure (13.67/13.74 s) no longer describes HEAD.
   - Change: add a final-commit row to the README.
5. **Info: join proving is not byte-reproducible either.** Different `joins/2.proof` bytes from identical children, cause not identified. Relevant to the deferred "repeatable trace baseline": it is not only K.

## Not checked

- Anything at `79c9f3f`: the generic baseline, the "before" for item 4, and the 4,202,096 KiB PhaseA peaks.
- The LTO, CGU, jemalloc and mimalloc reruns.
- The full-export planner worker numbers (497,676 → 745,892 KiB).
- The G8 extension directory and the 4-batch fixture (`VLEAN_ROWS=48`).
- The ignored tests, including `pinned_init_address_and_info`.
- Portability on a CPU without AVX2. Cross-verification ran on this host only.
- Byte-level panic behaviour of the old `&text[..80]` slice (reasoned, not run).
- Join nondeterminism root cause.
