# Review of the recorder results in e5f66f1..4c7db6f

**Verdict.** I found no correctness defect in the stuck-reduction cache. All the published numbers match their sources. The problems are in the tests and the evidence: the recorder's own test can't detect the behaviour it is named after, several G5 "single relation" negatives don't isolate their relation, and some G6 acceptance evidence is missing. I only read source and committed files; nothing was built or run.

## Is the cache valid across its lifetimes?

I checked every state the stuck result could depend on. None of them changes while the oracle is alive:

| Lifetime / dependency | What the code does | Holds? |
|---|---|---|
| Which checkers get the cache | Only the oracle in `admit_recorded` sets it (`tc.rs:2100`). `TypeChecker::new` and `tc.oracle()` sub-checkers get `None`, and so do the family, nested and inductive checkers. | Yes |
| Expression handles | `ExprStore::rollback` is only called in `certificate.rs`, `lib.rs` and `inductive*`, all outside the oracle. The emission code and `tc.rs` never roll back the store, so handles stay stable. | Yes |
| Declaration environment | A simple admission runs `env.add(c)` only after the oracle is dropped (`admission.rs:89`). The `env.add` calls in family/nested code are on paths that never enable the cache. | Yes |
| `lparams`, `opts` | Fixed for the oracle. `eager_reduce` only affects def-eq, never the `reduce_recorded`/`whnf_core`/`is_delta` path. | Yes |
| Recording `scope` | Scope errors are all `operational`, so they are never cached. On the simple-admission path `set_scope` runs once (`tc.rs:218`). | Yes, but unasserted (see 7) |
| Witness rollback | A stuck path commits nothing outside `attempt`/`alternative`. The cache stores no rank and no row. | Yes |
| Errors | The `?` exits before insertion. The row limit is `operational` and passes through `attempt`, `alternative` and `try_projection` (`rollback.rs` test). | Yes |
| Refusal on a hit | `*stuck` is reset on entry and restored on a hit, so a hit reports the same refusal as a recomputation. | Yes, but untested (see 1) |

## Is the measured evidence right?

- **results.md:** I cross-checked all 17 rows against `baseline.ndjson` and `recordings.ndjson`: port ms, emit s, rows and both loads match. The Lean medians match `native-kernel-timing/timing.ndjson`.
- **"Equal core":** this is backed by `class: ok` in `vlean-coverage/src/main.rs:239-272`, which compares the export root and the import cores against the importer.
- **counters.ndjson:** the claims hold. Discarded/attempted rows run 93.6–98.6%, and 1.73–2.88 M rows were discarded. Repeated misses run 98.21–99.89%. Literal widths are 3 / 6 / 3 / 1 bits.
- **Sampling claim in §10.24:** the frame `attempt::<(u32,u64), reduce_recorded::{closure#0}>` is the iota attempt (`record_iota` is inlined). It holds 88–98% of samples on every unit, so "most samples inside a speculative recursor reduction" holds.
- **regression.txt:** the per-binary counts sum to the stated 356 passed, 1 ignored.

## Findings

### 1. Medium: the recorder's own test cannot detect the behaviour it is named after
Test: `stuck_reduction_survives_witness_rollback_but_errors_are_retried` (`typing.rs:541-575`).
- **Cache hit not distinguished.** The second `reduce(neutral)` returns `(neutral, None)` with no rules whether or not the cache is consulted, because a stuck projection never commits rows. Deleting the lookup block (`typing.rs:372-379`) still passes; only the direct look at the map tests insertion.
- **Error part is vacuous.** The redex is a beta redex, which is never inserted even when it succeeds (its result is not `(e, None)`). So `!contains_key(&(redex,false))` holds whatever the error handling does.
  - An isolating version: a `Proj` whose structure argument needs one reduction row. Under row limit 0 the error passes through `try_projection`; assert it is not cached, then assert it reduces once the limit is lifted.
- **Refusal restore untested.** No test restores a non-`Other` refusal on a hit, although `try_projection` and iota can cache `TheoremUnfolding`, `NatOperation` or `StructureEtaMajorMismatch`. The design review (`g6-design.md` §4, Tests) asked for this, and for an exponential nesting fixture.
- `g6-dispositions.md` says "The rollback and retry test covers those lifetime and error boundaries." Given the above, that overstates what the test shows.

### 2. Medium: some G6 acceptance evidence is missing
- **No after-run on the controls.** Only `controls-before.ndjson` (30 controls) is committed. ROADMAP G6 requires a time and row comparison on the 24 small recordings plus the 6 G4 controls, with any increase above 5% explained. The design review set byte-identical certificates as the acceptance check. Neither is there.
- **The new recording can't be reproduced.** It ran `/root/vlean/target/g6/memo-worker` (`recordings-summary.json`), which has:
  - no binary hash;
  - no recorded build commit or features;
  - no instructions in `method.md`, which covers only the baselines and counter runs.

  `g6-dispositions.md` says the archive includes "the release binary hash, commands". That is true only for the baseline binary.

### 3. Low–Medium: unit 3679 and §10.24 are open
- 3679 stopped on private memory at 3 GiB after 22.67 s. No limiting operation was measured, which the ROADMAP accepts in place of finishing under 240 s.
- DESIGN §10.24 describes the diagnosis and the cache but not the outcome (16 replayed, 1 memory limit), and it doesn't link `results.md`. This may be intentional while fit and planning are still being measured, but the section is not self-contained yet.

### 4. Medium: the unsealed-family-stage test doesn't isolate the completion premise
Test: `judgment_boundary_unsealed_family_stage_needs_completion_with_an_imported_slot` (`direct.rs`, 4c7db6f).
- The injected `adm-family-type` row (`rank 1, last 0`, with `block`, entry, `Occurs` and formed-type premises left unset) breaks several premises besides `BlockDone`.
- In particular, `AdmissionSpan [1, block, rank, 0]` can never be satisfied for an imported IND slot. The rule forces `ind.rank = last = 0`, and a staged span needs `0 < first < last` (`family.rs:24-30`, `rule.rs` admission-span).
- So the trace would be rejected even without `BlockDone`. The test shows `BlockDone` is one of the unbalanced buses, not that it is the rejecting relation.
- The g5 disposition "It checks the completion bus separately from the batch-mode bus" is accurate. The test name and the module's "single targeted failed relation" claim overstate it. Asserting the exact set of unbalanced buses would fix this.

### 5. Low–Medium: the other G5 negatives isolate only within one relation class, and their deletion controls are tautological
- **One class only.** Each negative counts failures within one class:
  - the opening-hash and level-offset tests count failures only on `Compress` or `Range`, for both the baseline and the invalid row, and never evaluate polynomial constraints or other buses;
  - the open-hash constructor and exports negatives count only polynomial constraints.

  So "single targeted failed relation" (module doc) is shown only within that class.
- **The deletion controls can't fail.** `assert_lookup_rejects` and `assert_equation_rejects` remove the single failing interaction or equation, then assert there are zero failures. Given `len == 1` that is always true, so these controls add no evidence beyond the count. This conflicts with how the g5 dispositions describe them.
- **Minor.** The opening-hash test doesn't check that the one failing `Compress` step is the step producing `digest`. The `Address`/`LevelsHash` negatives use a made-up table that accepts only all-zero messages, so they show the lookup is wired to the record, not that a wrong address is rejected.
- The exports test is fine: the failing constraint is `valid.next = 0` (`boundary.rs:252-253`).

### 6. Low: regression.txt doesn't cover HEAD for K
It was recorded at bb77f35, which predates `direct.rs` (d7fd4da, 88ba340, 4c7db6f). Its 175 circuit tests exclude every G5 direct test. The trace and refcheck results still apply to HEAD, since neither crate changed after 5a3062a. The file should say it does not cover the kernel tests at HEAD.

### 7. Low: the cache key leaves out the Recording scope, and nothing checks that is safe
The design review recommended keying on `(scope, Query)`. The implementation relies on the simple-admission path never calling `set_scope` after `record_scoped`. That is true today but not asserted. If it stopped being true, a hit could also skip a scope error that a recomputation would raise. Replay would still catch any bad certificate, so this would cause divergence, not unsoundness. A `debug_assert` that the scope is unchanged, or adding the scope to the key, would close it.
