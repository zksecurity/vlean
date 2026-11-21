# G6 independent verification (range e5f66f1..4bd48d9, frozen at 4bd48d9)

Verifier worktree: `/root/.t3/worktrees/vlean/a3a5cf52-2c5f933d7d140236` at 4bd48d9, own target
directory `target-verify/`. Nothing was committed. Raw outputs of every run below are under
`target-verify/g6v/` in that worktree and in the session scratchpad
(`.../scratchpad/keys`, `suite.log`, `boot.ndjson`, `donors.ndjson`). Host: 16 cores, 30 GB.
Every memory-heavy run held `/run/lock/vlean-g4-0.lock`.

## Verdict

**Accepted with required changes.** No soundness, equivalence or completeness defect was found.
Every measured claim I re-ran reproduced: the recorder change, replay with equal cores, the cut
classification, all 30 control certificates byte for byte, the eight key files byte for byte, the
seven mutation checks, and the count. The required changes are to wording and to the cost
statement:

1. The decision log claim "no User row differs from its original text" is false for row 92.
2. Unit 3679 is a size limit, not a stall. With a higher cap it records and replays with an equal
   core at 2,455,939 rows, which is above the documented 2,097,152-row recorder cap.
3. The cost is given as a point estimate, and the 130–145% "verifier multiplier" range is shown as
   if it were a valid alternative. Neither describes what the data supports.

## Findings by severity

### Soundness defect
None.

### Equivalence or completeness defect
None found. The reasoning is in section A. There is one hardening note (N1).

### False or overstated claim

**F1. A User row was altered in the range (documentation).** `DESIGN.md` Appendix A, row 92. Its
source is "User, 2026-11-20". Commit 1f11523, which is inside the range, changed its topic cell to
"Implement judgment entries and test focused splits (coordinator note: supersedes the
implementation hold in row 56)".
- Command: a script over `git rev-list 4bd48d9 -- DESIGN.md` that parses Appendix A. It reports
  rows 56 and 92 as the only User rows that differ between e5f66f1 and 4bd48d9.
- Row 56 now matches `git show 0159439^:DESIGN.md` byte for byte. That part is correct.
- The G5 disposition moved the edit from one User row to another. The G5 reviewer had suggested
  this, but it does not meet the owner's rule.
- Change: move the supersession note out of the User row, for example into a coordinator row, a
  table footnote or §8.14. Otherwise record the owner's approval.
- Note: twelve other User rows (2, 5, 6, 22, 30, 31, 38, 49, 66, 67, 68, 77, 87, 94) were edited
  after they were first written. All of those edits came before e5f66f1, so they are outside this
  range. The wording "All 30 pre-existing rows with a User source match" in
  `g5-dispositions.md` is true only relative to 3c49b83.

**F2. Unit 3679 is described as a memory limit "during recorded iota". The measurement shows an
inherent certificate size (incomplete claim).** `DESIGN.md` §10.24 (the "Unit 3679 reaches the
3,072 MiB recorder limit" paragraph) and the 3679 row of `results.md`.
- I re-ran the same worker with `--private-mib 8192 --max-rows 8388608 --jobs 1`. Log:
  `target-verify/g6v/rec3679.log`.
- It emitted in **50.0 s**, with **2,455,939 rule rows** and 1,064,112 expressions. Sampled peak
  private memory was 6.39 GB. It replayed, and its export and import cores equal the importer's
  (`core3679.ndjson`).
- So the derivation exists and is checkable. It is 1.17× the 2,097,152-row recorder cap, about 3×
  the largest recovered unit (3566, 823k rows) and about 10× the K row budget.
- Memory is about 2.6 KB per retained row. The retained certificate dominates memory, not discarded
  speculation.
- `judgment_cut` on this certificate was killed by the memory cgroup after 12.7 s. The kernel log
  shows the OOM kill at 8.37 GB anon RSS against the 8 GiB cut scope.
- Change: state that 3679 records at about 2.46 M rows with a larger cap. State that the binding
  limits are the 2,097,152-row cap, the 3,072 MiB cap and the 8 GiB cut scope, not a search
  stall. Keep it as a failure in the count; that is correct under the documented screens.

**F3. The cost figure carries no donor uncertainty. The 130–145% sensitivity is not supported by
the calibration data (overstated precision).** `DESIGN.md` §10.24 (the last paragraph) and
`ROADMAP.md` G6.
- The 9,111 proofs and 97.45 / 127.46 h are a single draw of donors. Two runs of
  `scripts/g6v-donors.py`, a local copy of the count script with the donor seed exposed, give the
  spread:
  - Re-drawing donors per unit with 20 seeds: 8,325–9,395 proofs, 89.9–100.4 proof-hours.
  - Bootstrapping each stratum's donor pool, which is the honest sampling uncertainty: 6,512–11,905
    proofs over 30 replicates, median 8,669. Proof-hours were 75–124 (2nd–29th of 30), median 94.
    End to end was about 102–158 h, median 124.
- The spread comes from heavy-tailed donors: one 13-piece and one 5-piece unit among 26
  short-failure successes.
- In all 17 measured calibration batches, the summed singleton rows reach the 250,000-row cap
  (209k–250k). The packed rows are only 130k–172k, and measured cells (42–72 M) stay below the
  79.95 M cell limit. Batching is therefore row-bound.
- The packer's input is summed singleton rows and terms, and the calibrated ratio on that input is
  0.54–0.95. Multiplying that input by 1.30–1.45 is a ratio measured on a different input (packed
  terms). It forces batch splits that the measured batches show are unnecessary.
- Change: report about 9,100 proofs (bootstrap 6,500–11,900) and about 97 proof-hours (75–124).
  Report about 127 h end to end (about 100–160), conditional on the projection. Present the
  143–153 h figure as an upper bound from a mis-specified model, not as an estimate.

### Weak test

**W1.** The G5 direct tests (`crates/vlean-circuit/src/tests/judgment_boundary/direct.rs`) evaluate
the production constraint DAG on single rows (or on a row pair, for T3).
- They use test-written "table accepts" closures and do not balance real buses.
- They do detect deletion, as section E shows. Each deletion fails at the probe that locates the
  relation (`direct.rs:52` or `:139`), not at the negative-row assertion.
- That is acceptable deletion evidence for the named relation. It is weaker than a full-trace
  debugger negative, which exists only for the unsealed-stage case.
- No change is required. Do not describe these as "submitted to K".

### Documentation
- F1 above.
- **D-a.** `results.md` "Current fit" for the 17 units comes from the G4 cutter screen. Its piece
  layouts differ from the revised cutter. For 4321 I get [123791, 213224] against the archived
  [60694, 249924]. The piece count and classification are the same. The page says so in its last
  paragraph; it would be clearer in the table header.

### Note
- **N1.** The memo's correctness rests on two invariants that are only commented: the expression
  arena and `lctx` are append-only for the oracle's lifetime, and the scope is fixed. The second
  has a `debug_assert` (`tc.rs:197`). The first has no check. A `debug_assert` that compares
  `store.rollback_revision` at insert and at lookup would turn the comment into a check. The
  revision field already exists (`expr.rs:176-180`).
- **N2.** The judgment_cut and g6v_core binaries were built while my env-gated mutation hooks were
  present in `vlean-circuit`. The hooks are inert unless `G6V_MUT` is set, and it was never set for
  those runs. The vlean-coverage recorder binary was built before the hooks. The keys and full
  suites were built from clean `git archive` trees.

## A. Diff review

`git diff --stat e5f66f1..4bd48d9 -- crates` lists exactly the claimed files. Nothing trusted
changed behaviour:
- **`vlean-verify/src/export.rs`:** both hunks are inside `#[cfg(test)] mod comparison`. They
  change an import list and the skip message. This is test-only (confirmed).
- **`vlean-hash/vectors/README.md`:** documentation. `python3 crates/vlean-hash/vectors/check.py
  crates/vlean-hash/vectors/vectors.json` gives "86 cases, 164 fields, 0 mismatching cases".
- **`vlean-circuit`:** only `tests/judgment_boundary.rs` (`mod direct;`) and the new
  `tests/judgment_boundary/direct.rs`.
- **`vlean-plan/src/cut.rs`:** this is the untrusted cutter. It now materializes lazily, takes one
  top candidate per scale, then runners-up. Its output is glued and replayed. My cuts reproduced
  the export roots (section B).
- **`vlean-trace` memo:** `tc.rs` and `emission/typing.rs`. Between the measured worker at 5a3062a
  and 4bd48d9 the only change (cc35034) is a refactor and a `debug_assert`. Release behaviour is
  identical.

**Can the memo of stuck reductions change the outcome?** I found no scenario. Reasons:
- **Scope of the cache.** It lives in `oracle.stuck_reductions`, which is created fresh in
  `admit_recorded` (`tc.rs:2108-2111`) for one simple admission and dropped afterwards.
  Inductive and family paths build other checkers with the cache `None`.
- **Key stability.** The key is `(E, delta)`. Within the oracle's life no code rolls back the
  store. `Recording::rollback` (`emission/rollback.rs:66-127`) restores only witness state.
  Every `env.store.rollback` is in `lib.rs`, `certificate.rs`, `inductive.rs` or `nested.rs`,
  around whole declarations or inductive blocks.
  - Hence `E` handles and FVar ids (`Store::lctx`, append-only push at `expr.rs:372`) are stable.
  - An FVar's `LocalDecl` (type and let value) is fixed by its id. A change of local context gives
    different ids, so it cannot alias an entry.
- **Universe instantiation** is part of the `E` node (`Const(N, LL)`). The parameter scope is the
  admission's own `lparams`. The only `set_scope` callers on this path set the same lparams.
  Scope errors are operational ("undeclared universe parameter") and are never cached.
- **Determinism.** The stuck outcome is a deterministic function of `(e, delta)`, the
  environment and the options:
  - Insertion happens only on an `Ok((e, None))` return. Row-limit and other operational errors
    propagate before insertion, because `try_projection` and the iota arm convert only
    `NotApplicable`.
  - For recursor and quotient heads, the iota arm returns an error, not stuck, when native
    `whnf_core` would reduce (`typing.rs:489-498`). A cached iota refusal therefore always agrees
    with the native kernel.
  - Projection refusals depend only on the recorder's own deterministic reduction of the target.
  - The refusal label is re-derived identically, because `reduce_explained` resets `*stuck`.
- **Skipped side rows.** A cache hit skips re-emitting side rows of a failed attempt. Those rows
  were either rolled back or remain as providers, and any later consumer re-pushes what it needs
  (`push_fields` deduplicates). This can change byte order but not acceptance.
- **Empirically**, all 30 controls are byte-identical, including six 200k–540k-row certificates.
  7302 was produced 11× faster with identical bytes.

Conclusion: the memo cannot record a declaration the old recorder refuses, refuse one it used to
record, or go stale inside its scope, except through the uncommented invariant in N1.

## B. Recording, replay and cut classification (own binaries)

**Recorder run.** `vlean-coverage` built at 4bd48d9, SHA-256 cfcee685…e2be. Run via
`scripts/coverage.py` with `--seconds 240 --private-mib 3072 --max-rows 2097152 --jobs 3`, inside a
14 GiB Delegate=memory scope. Load at start 3.37 / 2.85 / 2.42, at end 3.21 / 2.88 / 2.46. Wall
time 62 s for 20 units.

**Results (measured):**
- 16 of 17 record. Emit times are 0.20–16.13 s (3566 12.21 s, 7993 16.13 s).
- For all 16, the rule rows and export root equal the worker's `memo-scan`, and the certificate
  bytes equal `target/g6/memo-certs/*.bin`.
- 3679 hits the private-memory cap: `resource-limit/private-mib`, 3,151,676 KiB at 23.45 s.
- 7302 / 18394 / 24423 emit in 5.56 / 9.39 / 4.34 s with 385,872 / 538,877 / 324,141 rows.

**Independent core check (measured).** `crates/vlean-coverage/examples/g6v_core.rs` is my own,
uncommitted tool. It loads the pinned export with `vlean_import` and replays each certificate
with `vlean_refcheck::check`. It then compares each export's address, info and axiom-set digest,
component by component, with the importer's declaration at that address, and does the same for
every import.
- Result: 19 of 19 replay, and every export core and import core is equal. The 3679 certificate
  from the 8 GiB run (2,455,939 rows) also replays with equal cores.

**Cuts.** Revised `judgment_cut` (0eb76e75…), run as `250000 --memory-mib 10240 --native` with a
120 s / 8 GiB scope and RAYON 4, serial under the lock. Dispatch 1-minute loads were 1.3–4.2. Each
glued export root equals the recorder's.

| Unit | Claimed | Mine | s |
|---:|---|---|---:|
| 4275 | one K | one K (12,808 rows) | 0.8 |
| 34333 | one K | one K (2,379) | 0.4 |
| 4321 | 2 pieces | 2 pieces | 36.5 |
| 5052 | 2 pieces | 2 pieces | 51.3 |
| 18841 | 3 pieces | 3 pieces | 44.8 |
| 3566 | cut-search deadline | deadline, 8 iterations, 635,410 rows remaining at 76 s | 120.2 |
| 7993 | cut-search deadline | deadline, 4 iterations, 251,572 remaining at 52 s | 120.3 |
| 7302 | 4 pieces | 4 pieces, same row layout | 97.6 |
| 18394 | 5 pieces | 5, same layout | 108.1 |
| 24423 | 7 pieces | 7, same layout | 85.3 |

18394 finishes within 12 s of the deadline, so its classification is load-sensitive. I did not
re-cut 3564, 7249, 17648, 24665, 46862, 50717, 50785 or 56673. For those, the classification is
checked against the archived outcomes only.

## C. Controls (measured)

I re-recorded all 30 controls with my binary: the 24 checked-in fixtures in
`crates/vlean-plan/tests/data/judgment-cuts`, unchanged in the range, plus 13263, 22756 and 26605,
plus 7302, 18394 and 24423 from the run above.
- All **30 of 30** are byte-identical (SHA-256) to the stored pre-G6 files. The G4 worker outputs
  have mtimes 05:31–06:31, before the memo commit at 09:13.
- Row counts are equal.

## D. Keys (reproduced by regeneration)

I extracted `git archive` trees of 4bd48d9 and e5f66f1 into the scratchpad, touched every file to
force a rebuild, and built each separately. Each build used my own copy of the four-key
serializer: K, L, J0 and J, `.pk` and `.vk`, via `bincode`.
- **All eight files are byte-identical** across my 4bd48d9 regeneration, my e5f66f1 regeneration,
  and the worker's saved bytes at e5f66f1 and b9b1f11.
- Example digests: K.pk 09260c40…, J.vk f793091b….
- The first attempt reused stale artifacts because cargo judged the archived sources fresh by
  mtime. I detected this from identical binary hashes and rebuilt. The final binaries differ (c0d4…
  and 6f64…).
- The pin test `cargo test --locked --release -p vlean-join judgment_boundary_production_key_pins`,
  built from the clean 4bd48d9 archive, passes against `docs/reports/g3-keys.json` (9.89 s, load
  3.89 / 3.28 / 2.84).

## Full regression suites (reproduced)

I ran `cargo test --locked --release -p vlean-trace -p vlean-refcheck -p vlean-circuit` from the
clean 4bd48d9 archive with RUST_TEST_THREADS=1 and RAYON 8, in a 10 GiB scope.
- vlean-trace 109, vlean-refcheck 72, vlean-circuit 181 passed and 1 ignored.
- **Total 362 passed, 0 failed, 1 ignored.** This includes
  `stuck_reduction_survives_witness_rollback_but_errors_are_retried`.
- 11:16:26–11:22:21. Load at start 4.98 / 3.58 / 2.95, at end 2.55 / 3.02 / 2.86.

## E. Mutation checks (reproduced, source-level deletion)

I deleted each constraint in the production program generator in my worktree (env-gated hooks in
`judgment.rs` and `boundary.rs`) and regenerated the production keys inside the test. I then ran
the six direct tests. Unmutated, 6 of 6 pass.

| Constraint deleted | Failing test (only that one) | Failure |
|---|---|---|
| T1: last Compress of the CORE chain in all ten openings | `opening_hash_steps_reject_invalid_outputs` | no Compress request for that output (`direct.rs:52`) |
| T2: `node.kind = kind` equation, all 11 open-hash AIRs | `open_hash_checks_constructor_and_digest_records` | no equation distinguishes the kind (`direct.rs:139`) |
| T2: Address record (CONST, PROJ) | same | no Address packet |
| T2: LevelsHash record (CONST) | same | no LevelsHash packet |
| T3: exports `valid.next = 0` transition | `exports_rejects_two_valid_mode_rows` | two valid mode rows satisfy all equations (`:139`) |
| T4: range on `kl`/`kr` | `level_offsets_reach_the_range_table` | no Range packet |
| G4 F2: range on open-expression `bound` | `open_expression_bound_reaches_the_range_table` | no Range packet |

In every case the cause is behavioural: the production program no longer issues the relation, and
the test notices. The inventory fingerprint was not involved. The hooks were reverted with
`git checkout -- crates/vlean-circuit`.

**Documentation checks:**
- Row 56 equals `0159439^` byte for byte (reproduced).
- §7.3 is byte-identical between 3c49b83, e5f66f1 and 4bd48d9 (reproduced).
- `git diff 3c49b83 4bd48d9` changes no pre-3c49b83 User row (only A.2 row 21, which is not a User
  row). Row 92 was changed in the range, as described in F1.
- D2: §12 item 7 is reworded. D3: the README documents fvar and judgment. D4: hashing.md says 86
  and 164. D5: §8.11 and §10.2 say 224. All are present.
- `docs/reports/reviews/g5-unsealed-stages.md` holds the scoped answer. I read the dispositions'
  summary of it. I did not re-derive its provider analysis.

## F. Count and cost

**Count (reproduced).**
- `python3 scripts/judgment-split-demo.py --count-strict --check` exits 0.
- `--calibrate-g4 --check` exits 0.
- `scripts/test-judgment-split-count.py` runs 3 tests, OK.
- `count.json` SHA-256 27925a7b…362b matches the receipt.

| | G4 | G6 |
|---|---:|---:|
| Evidence floor | 4,051 | 4,071 |
| Model | 40,794 | 40,842 |
| Jeffreys median | 50,694 | 52,316 (47,107–53,970) |
| Uniform-prior median | — | 50,687 (46,032–53,596) |
| Actually proved | 1,683 | 1,683 |

**How the new observations enter (audited in code):**
- The 17 deadline units, the 3 cut-deadline units, the 3 publication controls, the 40 extension
  draws and the 50 first-pass units replace or extend `outcomes` from `outcomes.json.gz`. An
  assertion requires this set to be exactly the repeat set.
- The 40 draws are re-derived from `extension.json`'s seed against the remaining G4 stratum frames
  and appended to the stratum samples. I re-derived them myself.
- Result: long_failure 16/20, short_failure 14/20, 30 fit in total.
- With the 16 recoveries, the strata go from G4 long 4/8 and short 5/12 to 23/28 and 26/32. "Large"
  goes from 9/12 to 11/12.
- The first-pass sample is re-derived from its seed and the frozen frame (SHA-256 checked). All 50
  are `ok` with equal export roots and are "fits one proof".
- Both priors are computed as `betavariate(x+a, n−x+a)` with a = 0.5 (Jeffreys) and a = 1
  (uniform), over 1,000 draws with the same seed. The interval is the 26th to 975th sorted draw.
  This is computed as stated.
- Caveat: the prespecification is supported only by commit order (09:47 and 09:58, before the
  10:22 outcomes commit). The seeds are deterministic and plausible.

**Cost.** The earlier verifier's 6,200–6,900 proofs and 99–109 h, and the worker's 9,111 proofs and
127 h, differ for two separate reasons:
1. **Different population (most of the gap).**
   - On the same model and the same 83% calibration, the G4 draw gives 5,303 proofs and G6 gives
     9,111.
   - K jobs rise from 1,654 to 2,679, prune jobs from 88 to 243, and rule rows from 383 M to 485 M.
   - The recovered failure strata now admit about 80% of their roughly 1,224 unsampled units,
     against about 45% in G4. They are imputed from donors whose mean piece count is 1.88
     (short-failure) and 1.22 (long-failure), against 1.2 and 1.0 in G4.
2. **Different calibration.**
   - The verifier scaled the model by the packed-layout ratio of 1.30–1.45, which is measured cells
     over model(packed rows, packed terms). The packer, however, feeds the model *summed singleton*
     rows and terms. On that input the 17 measured batches give 0.54–0.95, median 0.83.
   - All 17 batches are row-bound, so 83% and 100% give the same 9,111 proofs. Applying 1.30–1.45
     to singleton sums double-counts the missing interning.
   - The worker's calibration is therefore the better supported one. Applied to the G6 population,
     the verifier's multipliers give 10,085–10,759 proofs and 143.6–152.8 h, an upper bound from a
     mis-specified model.

The cost statement I would defend: about **9,100 proofs** (donor bootstrap 6,500–11,900), about
**97 proof-hours** (75–124), and about **127 h end to end** (roughly 100–160). This is conditional
on the projected population and the archived per-job timing model, which I did not re-measure.

## G. Unit 3679

- **From the saved profile (checked against log).**
  - Of the final 100 samples, 100 are inside `attempt(reduce_recorded closure)`, the record_iota
    attempt. 65 include `instantiate_memo` and 30 include `fvb`.
  - The full run has 1,125 samples. 853 are in that attempt and 629 in instantiate.
  - These are CPU samples; they do not attribute memory.
  - "While reducing the major premise" is an inference. It is consistent with `reduce_explained`
    nested in the attempt, but the stacks do not prove it.
- **My measurement.** It records at 8 GiB in 50 s with 2,455,939 rows and replays with equal cores.
  The cut is OOM-killed at 8 GiB.
- **Assessment.** It is not another rollback or search artefact at the memory level. Memory tracks
  the retained certificate, and the counter run's discard rate is the same as for the other
  units. Under the current catalogue this is an inherent certificate size.
- **Open question.** I did not determine whether that size is itself inflated by the recorder's
  choice of derivation. The native kernel takes 8 ms.

## Per-claim status

| # | Claim | Status |
|---|---|---|
| 1 | No rule, circuit, hash, format or key change; export.rs test-only; 8 keys identical | **Reproduced** (diff read, keys regenerated at both revisions) |
| 2 | 16/17 record in 0.13–16.61 s, replay with equal core; 3679 hits 3,072 MiB in iota | **Reproduced** (my times 0.20–16.13 s at load about 3.3; cores checked independently). The 3679 cap is reproduced; "while reducing a major premise" is checked against log only. See F2. |
| 3 | 7 one-K, 7 split, 2 deadlines; 7302/18394/24423 give 4/5/7 pieces | **Reproduced** for 10 units (2 one-K, 3 split, both deadlines, all three former deadlines). The other 8 are checked against log only. |
| 4 | 24 small + 6 controls byte-identical; 362 tests pass | Controls **reproduced** (30/30). Tests **reproduced** (362 passed, 1 ignored). |
| 5 | Rollback >93%, >98% repeated lookups, small literals, memo fix | Numbers **checked against log** (`counters.ndjson`: min 93.56%, 98.21–99.89%, max 7 bits). The fix's effect is reproduced. "Arithmetic not the cause" is inference, supported by recovery without arithmetic changes. |
| 6 | G5 mutations, row 56, User rows, §7.3, D2–D5, scoped answer | Mutations **reproduced** (7/7). Row 56 and §7.3 **reproduced**. The User-row claim is **not confirmed** (F1, row 92). D2–D5 are present. The scoped answer exists but was not re-derived. |
| 7 | Counts and intervals; 50/50 first-pass; 30/40 extra fit | **Reproduced** (`--check`, re-derived draws and classes) |
| 8 | 9,111 proofs, 97.45 / 127.46 h; 143.61–152.85 h | Arithmetic **reproduced**. The precision is overstated and the alternative range is not supported (F3). |

## What I could not check

- I did not re-cut 8 of the 16 units.
- I did not re-run the profiler, the counter build or the 3,072 MiB 3679 sample. I re-ran the
  memory limit, not the stack sampling.
- I did not re-derive the scoped block-stage analysis or the strict-root proofs.
- I did not re-measure the per-job timing model behind the hours.
- I made no K proofs beyond the named tests.

## Statement I would sign

Of the 59,979 `Init` names, 1,683 are actually proved and joined from the empty root in the two
verified strict roots. A further 4,071 have current replay, measured K fit and an evidenced
import closure, though G6 added no new proofs.

The measured failure strata project 52,316 names (95% predictive interval 47,107–53,970 under a
Jeffreys prior; 50,687 with 46,032–53,596 under a uniform prior) as fitting K under the 240 s
recording and 120 s cut screens. This assumes historical first-pass successes still fit; 50 of 50
did on a fresh check.

Proving that projected population should take about 9,100 proofs, with a donor-bootstrap range of
6,500–11,900. That is about 97 proof-hours (75–124) and about 127 h end to end on this host
(roughly 100–160 h). The 143–153 h figure rests on a mis-applied packing multiplier.
