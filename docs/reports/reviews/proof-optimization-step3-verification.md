# Step 3 review: e4aa96f..dc86b47 (proof-optimization-sources)

I read this only through git objects (`git diff`, `git show`, `git log`). I did not build, run or edit anything. All line numbers refer to `dc86b47`. I read the committed pair reviews last, and only to compare them with my findings.

## Verdicts per item

**1. Scope: PASS.**
- Under `crates/`, the diff touches only these files:
  - `vlean-circuit/src/witness.rs`
  - `vlean-spike/src/interactions.rs`, plus `rustc-hash` in its `Cargo.toml` and `Cargo.lock`
  - `vlean-plan/src/pipeline.rs`, plus an `[[example]]` entry in its `Cargo.toml`
  - `vlean-trace/src/env.rs`
  - tests: `tests.rs`, `natural_mutations.rs`, `judgment_boundary/coverage.rs`, the new `mutation_sweep.rs` and the new `vlean-spike/tests/lookup_order.rs`
- Nothing changed in `air.rs`, `air/`, `rule*`, the join/link/verify crates, buses, public values, `app_params_with_100_bits_security(24)`, keys or pins.
- Every changed function in `interactions.rs` is witness-side. It has only these production callers: `vlean-circuit/src/witness.rs:1350-1396` and `vlean-spike/src/kernel/witness.rs:327-334`.
  - Specifically: the `LookupCounts` hasher, `eval_node`/`dependencies`/`interaction_rows`, the parallel `collect_lookups`, `count_table`, the sorted `messages_on_bus`, and the pruned `assign_multiplicities_where`.
  - None of these is reachable from keygen or `Air::eval`. `eval_all` keeps its semantics.
- No negative test was weakened. The edits in `tests.rs:4081,4129`, `natural_mutations.rs:211` and `coverage.rs:32,134` only change map construction or type (`HashMap::from` → `collect()`, `new()` → `default()`). One test module was registered in `tests.rs:6`.

**2. Trace generation (B, C): PASS (complete and deterministic, as far as reading can show).**
- **Incremental counting** (`witness.rs:1350-1376`): equivalent to the old full recounts.
  - `collect()` produces `None` for a table with no rows entry (`trace` returns early with `?`). So after `scopes`/`unions` and `subsets`, `count_table` adds exactly the contribution of each newly generated table. `collect_lookups` is by definition the sum of `count_table` over the present traces.
  - If a named table was already present (seeded by the edit hook, or an empty entry giving a height-2 padding trace), `replaced` becomes true and the whole map is recomputed. The mixed case (first table new, second replaced) also ends in a full recount, so nothing is counted twice.
  - The old code also never regenerated any other table after `scopes`/`unions`/`subsets`, so a side effect on `records` would have been ignored before and after alike.
- **Pruning** (`interactions.rs:97-160`):
  - The roots are every lookup's count plus its message for `count_table` (`:207-209`), and every provider message for assignment (`:295-297`). The provider count is `-col` and is zeroed beforehand, so it is never read.
  - The reverse sweep relies on operands having lower indices than their consumers. `eval_all` already assumed this too (it indexes `vals` while pushing). Unneeded slots stay zero and are never read.
  - The same needed set is evaluated on every row, including row 0 and the last row, with the same `is_first`/`is_last` flags. Wrap-around `next` is unchanged.
- **Padding reuse** (`witness.rs:1214-1224`):
  - `Spec::witness` (`air.rs:779-841`) is a pure function of `(input, next_input, records, public, last)`. It takes no row index and has no interior mutability.
  - The old rows `i ≥ rows.len()` were `(empty, empty, i+1==h)`. So rows `rows.len() .. h-2` are identical, and the last row is built separately with `last=true`.
  - The last real row still receives `next = empty` and `last = (i+1==h)`.
  - No underflow: `h ≥ 2` and the branch requires `rows.len() < h`.
  - Groups (`group_trace`) are unchanged.
- **Parallelism**:
  - `collect` writes each table into its own slot (`:1265-1272`).
  - `collect_lookups` (`:165-185`) merges by exact field addition. Map iteration order may vary with the reduce tree, but every consumer is order-independent:
    - `messages_on_bus` sorts.
    - `poseidon_trace` sorts and dedups (`witness.rs:1297`).
    - Assignment uses `remove` while visiting traces in AIR order and then row order, so "first eligible row" is deterministic.
    - `retain` only filters.
- **Canonical order** (`:219-231`): lexicographic over `as_canonical_u32()`.
  - This is a total order on the canonical representatives: no Montgomery form, no hash.
  - The keys are distinct, so `sort_unstable` is deterministic.
  - `lookup_order.rs` guards this order.
- Nothing I found would make the prover fail late or produce a different trace. One remaining gap: no debug assertion checks the topological-order assumption.

**3. Pipeline (A, D): PASS with low-severity issues (findings 4, 5, 7).**
- **Fallback** (`pipeline.rs:570-585`):
  - It cannot loop: there is one shared attempt, then one pass over batches `0..count`.
  - Nothing is recorded twice. `make_certificate` (`:329-345`) keeps any published file that `check_cert` accepts and rebuilds the rest through atomic `publish` (temp file `partial-<pid>`, `:78`).
  - Each retry runs in a fresh scope with the same plan-memory limit as the shared worker (`uses_plan_memory("certificate")`).
  - The original error is printed to stderr only. The returned error is the batch error, which carries `memory_recovery` (`:711-712`).
- **Huge pages** (`:678-680`):
  - The variable is set on the `systemd-run` child only, and only when `GLIBC_TUNABLES` is completely absent. Any caller value, including `''` or a different tunable, passes through untouched, which also means the hint is then not added.
  - On older glibc the unknown tunable is ignored; with THP set to `never` it has no effect.
- **Paired scheduler**:
  - It is off unless `VLEAN_WORKER_SLICE` is set (`:589-608`). The slice name is validated, and its `MemoryMax` must be finite.
  - Pairing is admitted only when the single-scope limit is at most half of the slice and there are at least 2 threads (`:671-675`). Each scope keeps its own `MemoryMax`/`MemorySwapMax=0`, and the slice enforces the aggregate.
  - Threads are split `t/2` and `t − t/2` (`:626-628`). An odd job out inherits the caller's settings, as before.
  - The pairs are kernel×kernel and link×link (each stage is a barrier), plus first-layer joins whose children are all links (`:612-619`). The remaining joins run in plan order (children < i, which `validate_plan` checks). The `final` job and its root check are unchanged.
  - Artifact paths differ per pair, except when two batches have identical boundaries (finding 9). Temp names carry the worker's pid, and rename is atomic.
  - The run lock is held for the whole run. With a slice, each worker inherits the lock file description on stdin (`:685`), so an orphaned worker blocks a resumed run.
  - On resume, each worker validates and reuses finished artifacts through `ensure_proof`/`make_certificate`. A pair interrupted after one job finished just reuses that job's artifact.
  - Nothing is verified less than before.

**4. `env.rs`: PASS.**
- The regression was specific to `il` lines. Before 398f744, `Import::read` consumed the whole file before `env::load` ran, so a later malformed line was reported cleanly. The importer stores `il` children without resolving them. In the single pass, the environment then indexed `lv[x]` and panicked first.
- `level()` (`env.rs:304-309`) now rejects both out-of-range indices and `u32::MAX` gaps for `succ`, `max`, `imax`, `sort` and `const` levels.
- Expression and name references (`:354-356`, `:394-396`) still index without checks. But in the single pass `Import::parsed_line` runs first on the same line and indexes those references in `add_expr` (`vlean-import/src/lib.rs:542,578`). So the old two-pass loader panicked there in the same way; this is not a new regression.
- The new code rejects strictly more than before: level gaps used to be passed on silently as id `u32::MAX`. That is acceptable for untrusted input.
- The README's statement ("other cases predate the level regression") is accurate.

**5. Mutation sweep (F): PASS as a regression guard, but narrower than its description (finding 3).**
- What it does right:
  - It uses the real verifying-key DAG (`m.vk`, from `KernelCircuit::keygen`) through `eval_all`, on both affected windows `(prev, r)` and `(r, next)` with the correct first/last flags.
  - The bus check is an exact per-message signed delta over all of this AIR's interactions. For a single-cell change in one AIR this is equivalent to global bus balance. It does not use the prover's debug checker for the mutated case.
  - The baseline is validated by `engine.debug` in `Mutations::honest` (`nested.rs:201-205`).
  - Every row and kind is pinned by assertions: width 156, column 0, `kind`, closed binder, the zero padding row. `rows[..2]` and `find(..).unwrap()` panic rather than skip.
  - There is no early return, no `catch_unwind`, and no skipped kind. A newly accepted cell outside the lists fails the `assert!` at `:117-121`.
- "Zero cofactors on inactive maximum selectors" (f10619a, `:9-13`, `:41-46`):
  - `maximum` (`air.rs:628-635`) constrains `product = choose_a·(a−b)` without a gate, while `boolean(choose_a)` is gated.
  - On an inactive row, `choose_a` is therefore free exactly when `a = b`. The guard allows columns 143/147/151 on CONST/FVAR/PAD rows only when `maximum_tied` holds on the original row.
  - That logic is right. Whether `128+limb` and `136+limb − [limb=0]·142` really are `a` and `b` for each limb depends on the column layout, which I did not trace.

**6. Documentation: mostly consistent, with two concerns (findings 1, 6).**
- The arithmetic checks out:
  - 3679: 11.183 → 8.997 s, −19.6%.
  - PhaseA: 45.173 → 37.577 s, −16.8%.
  - Four batches: 75.91 → 63.20 s, −16.7%.
  - Every "maximum KiB" equals the largest per-run value.
  - The DESIGN and README tables agree.
  - The "5.10 s spread" is between the first two runs of the old THP trial (17.57 vs 12.47), which the README says explicitly. DESIGN's shorter wording reads as a spread over the whole trial, which was actually 6.48 s.
- "Provably cannot exceed the memory budget" does not appear in any committed file. The committed text claims only kernel enforcement plus admission by hard limits, and that matches the code.
- "No aggregate peak RSS is reported": the README explains that the sample was read after the transient slice had exited. This is honest, but it means the 20 GiB pairing was never observed under load. Only the configured limits were checked.
- **THP timing.** Commit timestamps cannot bound when the measurements ran:
  - Three commits share 10:57:43, two share 10:40:35, and seven trace-generation trials (builds plus runs) were committed within 8 minutes.
  - The required THP runs add up to 308.8 s of recorded wall time (plus process startup), so they fit inside 6–10 minutes only if the binary at 6f0a761 was already built and nothing else ran at the same time.
  - The plain runs (11.11–11.27 s; 44.97–45.46 s) match the earlier clean step-2 baseline (11.65/11.32; 45.48/44.57), so contention inflating the plain runs is not visible. The final 7.7 s also equals 9.0 s (THP) minus the 1.36 s trace saving.
  - My conclusion: the numbers are plausible and internally consistent, but they cannot be confirmed by reading. Run order was fixed (plain then THP), which the README acknowledges.

**7. Hygiene: PASS with one finding (finding 2).**
- All 29 subjects are single-line, imperative, and in the style of the earlier log.
- No commit has a body or trailer (29 non-empty message lines for 29 commits).

## Findings, most severe first

1. **Medium (measurement/policy).** The 3949 end-to-end result does not match the claimed trace and THP gains.
   - Location: `README.md` final table ("native / 3949 K | 26.43 | 3.606 | 7,958,896") against e4aa96f `README.md:234` (3949: 28.97 s, 8,025,232 KiB) and the trial table (3949 trace 11.930 → 3.856 s).
   - Scenario: trace generation alone dropped by about 8 s and THP was meant to add roughly 15–20%, yet the wall time fell only 2.5 s. The time outside trace generation rose from about 17 s to 22.8 s.
   - This is a single run, close to the 10 GiB scope cap, where THP can increase reclaim and compaction stalls. The THP default was decided on 3679 (2.3 GB) and PhaseA (4.2 GB) only.
   - Change: run 3949 natively three times each with `GLIBC_TUNABLES` unset and `''` (and the e4aa96f baseline if possible), so that the default-on policy is backed on a near-cap unit. Otherwise state explicitly that it is not.

2. **Low-medium (hygiene/bisectability).** Commits `57fd48f`..`b2e628c` do not compile the `vlean-circuit` test target.
   - Location: `tests.rs:4081,4129` and `natural_mutations.rs:211` built `HashMap<_, _, RandomState>` and passed it as `&mut LookupCounts` (now an FxHashMap). `babdb7e` fixed this.
   - Scenario: `git bisect` across C or D cannot run the circuit tests. C's "keep" decisions were taken without the circuit test suite (the C review notes this as well). The README admits the first workspace run failed to compile.
   - Change: squash `babdb7e` into `57fd48f` before merging, or record the broken range.

3. **Low (test claim scope).** The mutation sweep covers far less than "honest kernel traces".
   - Location: `mutation_sweep.rs:84-85` and `:138-196`. It covers 8 rows of `expression-2`, 2 rows each of `inst-app`, `red-app` and `red-beta`, one padding row, and 6 rows of each range AIR. It tries 3 values per cell (`+1`, `0`, `2^30+7`).
   - The allow-list is one-sided and works on column ranges. For example, on the PAD row almost every column is allowed for any value (`:57-58`).
   - Scenario: a new freedom on any other AIR, on a different row kind, inside an allowed range, or only for a specific value (say 2) passes.
   - Change: describe it in docs and review text as "these fixtures, rows and three values". Optionally, also assert that each allowed cell is in fact accepted, to keep the list minimal.

4. **Low (diagnostics).** `paired_jobs` drops the right job's error when both jobs of a pair fail.
   - Location: `pipeline.rs:632-635`.
   - Scenario: two kernel jobs are OOM-killed at the same time. Only the left one's recovery advice is returned.
   - Change: when both fail, combine the two errors, or at least `eprintln!` the second.

5. **Low (diagnostics).** After a shared-worker failure, the message refers to the wrong batch, and that message is not returned.
   - Location: `pipeline.rs:714-717` with `:576-579`.
   - Scenario: the shared worker fails in batch 3. The text printed to stderr is "certificates 0 failed …, units [batch 0 units]". If the retries then succeed, the run succeeds with no record of the failure outside stderr.
   - Change: give the shared job its own message without per-batch units. Acceptable as it is.

6. **Low (docs/policy).** Content was added to files the project wants lean or has already removed.
   - The `DESIGN.md` hunk adds per-run tables, a duplicate of the README table, and trial history ("first glibc huge-page trial had a 5.10 s spread").
   - The `ROADMAP.md` hunk edits a file that `main` has deleted. The checkout shows `UD ROADMAP.md`, so the canonical-trace note will be lost in the merge.
   - Change: keep DESIGN to the policy and the final figures it needs. Move the ROADMAP sentence into DESIGN if it should survive.

7. **Low (operations).** Runs sharing a slice get misleading advice when killed.
   - Location: `pipeline.rs:711-712`. If two runs share the slice, the kernel OOM-kills a worker that is still inside its own cap, and the user is told to use a smaller `--rows`.
   - The README documents the kill but not that the advice is wrong in that case.
   - Change: one sentence in the README, or check the slice's `memory.events` before advising.

8. **Nit.** `dependencies` (`interactions.rs:97-133`) assumes operands come before their consumers without asserting it. Add a `debug_assert!(left_idx < i)`.

9. **Nit.** Two batches with identical `(import_chain, export_root)` share the same kernel path (`pipeline.rs:55-62`). Paired, they prove the same statement twice at the same time. This is benign (atomic rename, same statement) and documented.

10. **Nit.** `vlean-plan/Cargo.toml` now builds `docs/reports/proof-optimization/trace_bytes.rs` as a workspace example. A production manifest now depends on a file under `docs/`.

## Not established by reading (needs someone who can run things)

- The trace digests: identical full-trace SHA-256 at 1, 8 and 16 threads on the four certificates for `dc86b47`. Rerun `trace_bytes` with several `RAYON_NUM_THREADS` values and repeated runs to catch merge-order effects.
- That `maximum_tied`'s columns (128+l, 136+l, 142) are the `a`/`b` operands of the three `maximum` calls in `expression-2`. Also the reviewers' "767 observed free pairs".
- That the sweep fails on a planted freedom. For example, temporarily drop one `boolean` gate on a fixture row, or remove an entry from the allow-list, and confirm the test fails.
- When the THP and final measurements actually ran, and whether builds or other runs overlapped them. Check the timestamps and contents of the `.time` and log files under `target/step3/` and the THP run directories against the 10:33–10:40 window.
- The 3949 timing anomaly (finding 1): repeat with and without the hint, and against e4aa96f.
- The paired scheduler under real memory pressure: the aggregate `memory.peak` of a persistent (not transient) 20 GiB slice during a paired four-batch run. Also behaviour when a worker is killed mid-pair, followed by a resume.
- The fallback with a real OOM in the shared certificate worker: per-batch retry, prefix reuse, and the error text.
- That `cargo test --workspace` passes at `dc86b47`, and that the key and pin tests are byte-identical to e4aa96f.
