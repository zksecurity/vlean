## Review of item A: 3677f02, ef601a7, 6f0a761, 4205cb5

**I found nothing blocking.** The circuit and pins are unchanged. `git diff 3677f02~1 HEAD --stat` over `vlean-circuit`, `vlean-join`, `vlean-link`, `vlean-spike` and `vlean-verify` is empty. The four commits touch only `vlean-plan/src/pipeline.rs`, `vlean-trace/src/env.rs`, docs and the benchmark scripts. The worktree does have uncommitted test-only changes that are not part of these commits: `crates/vlean-circuit/src/tests.rs` (+1 line), the untracked `crates/vlean-circuit/src/tests/mutation_sweep.rs`, and `DESIGN.md`.

### 3677f02: verification report archive
The report is only archived. Finding 1 (THP), finding 2 (shared scope and lost recovery hint) and finding 3 (level panic) are the ones the next three commits address. Findings 4 and 5 (numbers row, join nondeterminism) are not addressed here, which is acceptable if they belong to A4.

### ef601a7: shared certificate worker fallback
**The fallback is correct.**
- `ordinary_certificates` (`crates/vlean-plan/src/pipeline.rs:565`) first tries the shared worker when there is more than one batch. If that fails, it runs per-batch `certificate` jobs in order, each in its own fresh `MemoryMax` scope. With one batch it goes straight to the per-batch path, which matches the old behaviour.
- **Prefix safety:** after a failure, `make_certificate` (`:329-345`) re-runs `check_source` and keeps an existing `dest` only if `check_cert` accepts it. Anything else is rebuilt, re-checked and written through `publish`. A file left half-written by the killed shared worker is therefore rewritten, not trusted.
- **Error path:** the per-batch failure now gives the `memory_recovery` hint again (`:618`). The final error is the batch error, which the unit test checks (`:704-724`).

Objections (all minor):
1. Every shared failure triggers the retry, not just memory exhaustion. A deterministic failure, such as a `check_source` mismatch or a bug, therefore re-reads the source and fails again in batch 0. That costs extra wall time and gives a clearer error, which is acceptable. The shared worker's error appears only on stderr, not in the returned error.
2. If several batches are needed, the run pays for the shared attempt plus one `Source::new` per batch. This is not mentioned anywhere except the one README sentence.
3. That README sentence ("If the shared ordinary certificate worker fails…") sits under the "Worker allocation policy" heading (`docs/reports/proof-optimization/README.md`, last line), where it is misplaced.

### 6f0a761: level references
**This fixes finding 3 correctly.**
- `level` (`crates/vlean-trace/src/env.rs:304-309`) rejects indices past the end and gaps left by `set`'s `u32::MAX` fill. It covers `succ`, `max`, `imax`, `sort` and the `const` universe lists.
- `lv[0] = ZERO` is still pre-seeded. Real arena ids are never `u32::MAX` in practice.
- Both cases in the test (forward-before-bad-line and a gap) assert an `Err` containing "unknown level".

Remaining gaps (low, producer-only):
1. Expression references still index without checks: `ex[x]` at `:355`/`:373` and `md[c]` at `:352`. Unlike levels, a gap in `ex` does not panic. It silently passes `u32::MAX` as an `E` into `store.mk`. The importer probably rejects these first (the report lists panics in `vlean-import` `lib.rs:542/578`), but I did not confirm that for gaps.
2. `l.param.unwrap()` and `s["pre"].as_u64().unwrap()` can still panic on malformed input.

The verifier's own parser (`vlean-verify/src/export.rs`) is a separate path that this commit does not touch, and I did not review it here.

### 4205cb5: glibc THP default
**The decision is reasonable, and I have no objection to adopting it.**
- The benchmark has three interleaved repetitions per configuration at 6f0a761. 3679 is 19.6% faster and PhaseA 16.8% faster, both above the 3% threshold. The RSS change (+1.7% on 3679, −0.8% on PhaseA) is inside the 5% limit. This agrees with the step 1 report's rerun (about 19%).
- The 3679 RSS of 2.28 GB versus 3.64 GB in the step 1 report comes from the Phase D circuit commits in between (`b22f1ae` and others), not from THP.
- **Mechanism:** setting the env only when `var_os("GLIBC_TUNABLES").is_none()` (`pipeline.rs:591-594`) is right. `systemd-run --scope` execs in the caller's environment, so the variable does reach the workers. `GLIBC_TUNABLES=''` opts out, and any other setting is passed through as documented.
- **Determinism:** `unit.sh` still checks the certificate SHA, and keys and pins do not depend on the allocator.

Objections:
1. **Pair order is fixed.** Every pair ran plain first, then THP, so any warm-up favours THP. The gap (~2 s on the unit, ~8 s on PhaseA) is far beyond the spread, so this does not change the conclusion. The text should still say it, or one pair should be run in reverse order.
2. **Hidden opt-out.** A caller who sets `GLIBC_TUNABLES` for anything else (for example `arena_max`) silently loses the huge-page hint. That is documented, but easy to miss. Appending to an existing value would be friendlier, though this is only a nit.
3. **Budget calibration.** The planner's memory budgets were measured without THP. Huge pages can raise RSS near `MemoryMax`. +1.7% is small, and ef601a7's fallback reduces the risk for certificates. The `kernel` stage has no fallback.
4. **Scope.** The benchmark scripts (`prove.sh`, `phase.sh`, `unit.sh`) now also default to THP, so later figures are not comparable with the earlier "native" rows unless they are labelled. Keep that in mind for A4.
5. **Docs:**
   - The policy paragraph is repeated word for word in `README.md`, `DESIGN.md` §10 "Worker allocation policy" and the report README. The table is repeated in DESIGN and the report.
   - Per the "DESIGN is lean" rule, the DESIGN copy should hold only the policy and a link. The run table and the sentence about the earlier trial's 5.10 s spread and 14% PhaseA gain are history that belongs in the report.
   - The edited DESIGN line at ~7653 is no longer wrapped like its neighbours.
