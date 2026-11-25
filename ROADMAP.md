# vlean roadmap

Status as of 2026-11-20. Phase B and M2 are complete. The independent review and
acceptance results are in DESIGN.md section 10.17. Full Init proving remains open.
Steps 1 to 4 are done. Step 5 (tracer and measurements) is in progress, and
the kernel port checks `Init` and `Lean`. Phase A is done, including the native CPU proofs and
measurement baseline in A5. C1 inductive admission is in progress. In C3, nested
inductive admission is checked in the rule catalogue and the circuit (no rule is reference-only;
the AIR replay accepts all 1,022 blocks of the pinned `Std` scan); the nested block encoding is
specified and proposed as final; the owner left decision 38 open on 2026-11-18 and work proceeds
on that encoding. The whole-export `Init` coverage baseline is complete (see "Next run"). The section 7 link and join
are implemented and measured in `DESIGN.md` sections 10.12 and 10.13. The B3 planner,
scoped proving pipeline and native theorem verifier are measured in section 10.14.
The B4 publications on real Init declarations and their native theorem checks are in section 10.15.

`DESIGN.md` is the source of truth for the design. This file says what to build, in what order, and
how to tell that a step is done. Read `DESIGN.md` first, in particular its "How to read it" notes,
the glossary (Appendix C), the stack notes (Appendix D), and the list of things not yet specified
(Appendix E). The rule catalog is `docs/rules.md`; the hashing spec is `docs/hashing.md`.

## Rules for working on this plan

- **Record results in `DESIGN.md`.** When a step settles something listed in Appendix E or in the
  open questions (section 14), write the answer into the design document, remove the item from the
  list, and add a row to the decision log if a real choice was made. Tick the box here.
- **Do not reopen user decisions.** Rows marked "User" in the decision log (rows 1 to 18, 22, 30 to 33,
  35, 36, 38, 49, 50, 53 to 56, 66 to 72 (67, 68 and 70 are superseded), 74, 75, 77, and the revisions of rows 2 and 18) were decided or confirmed by the user. If a step
  shows one of them is wrong, stop and report; do not work around it.
- **Pinned stack.** stark-backend tag `v2.1.0` (commit `a6b4761`) and openvm commit `df4e8c5`;
  Lean `v4.36.0`, lean4export `df81913`, Mathlib `7bf7466` (Appendix B); Rust 1.100.0
  (`rust-toolchain.toml`, Appendix A row 50). Do not upgrade without asking.
- **Trusted and untrusted code.** The rule catalog, the circuits (and later the DSL), `vlean-hash`,
  and the verifier are trusted and are reviewed against the security checklist (section 12). The
  importer, planner, tracer, and prover are not trusted and need to be correct only for
  completeness.
- **Naive first.** Until phase D, prefer the simplest construction that is sound: one AIR per rule,
  no shared interaction slots. Batches are cut by row and memory budget (decision 57; one batch
  per module does not fit the measured sizes). Write down what is deliberately naive so that
  phase D knows what to optimize.
- **Words.** "Core" is the hashed triple of section 5.1. Lean's bundled library is called `Init`
  here. "Base calculus" means the type theory without inductive types.

## Order of work

```
done:  step 1 spike   step 2 hashing   step 3 importer   step 4 rule catalog v0
                                                              │
step 5 tracer (port done) ──> A1 certificate format ──> A2 tracer emission ──> A3 reference checker
                                                                                   │
                                     A4 naive kernel circuit ──> A5 first proof <──┘
                                                                     │
                     B1 link ──> B2 join ──> B3 planner, verifier ──> B4 multi-batch root
                                                                     │
                     C1 inductives ──> C2 literals, quotients ──> C3 nested inductives
                                                                     │
                     D  DSL, rule groups, measurements-driven optimization, GPU
```

Step 5's measurements run alongside circuit work. The order above shows the original composition
sequence. C1 admission was started after A5 and can be proved natively without composition.

## Done

### Step 1. Stack spike (`crates/vlean-spike`, throwaway)

Done 2026-11-17; results in `DESIGN.md` section 10.3.

- [x] Workspace with the pinned dependencies; toy kernel circuit (two store AIRs on one bus,
      `Inst`, a ranked judgment provided by two rule AIRs, a chained-hash import AIR, optional
      AIRs); negative tests; link-like and join-like circuits on `VerifierSubCircuit`; a tree of
      depth 3 verified natively against expected key commitments.
- [x] Answers: several providers on one bus work natively and recursively; `VerifierSubCircuit`
      accepts the key (exact criterion recorded); two join keys, one shared AIR list of 42 AIRs;
      fits the leaf and internal presets; recursion node cost measured (upper bounds, shared
      machine); OpenVM's Merkle sub-AIRs do not fit vlean's tree.
- [x] Review fix: conclusion ranks are range-checked (a wrap-around cycle was possible).
- Caveats: bus-imbalance rejection is argued from GKR soundness, not exercised (the prover refuses
  such traces); OpenVM's `VerifierPvsAir` needs equal child depths, so vlean builds a variant
  (decision 28, phase B2).

### Step 2. Hashing spec and `vlean-hash`

Done 2026-11-17: `docs/hashing.md` (v2), `crates/vlean-hash`, 73 vectors.

- [x] Header-last compression, tagged tree nodes, Nat in base 2^24, String as code points,
      kernel-only block-member infos (decisions 30 to 33).
- [x] v2: Lean names bound into addresses (decision 2 revised by the user); leaves carry no name.
- [x] Independent Python implementation (`vectors/check.py`) agrees on every vector. It was written
      from the spec by a separate agent for v1 and updated by hand for v2.
- Open: the nested block encoding is specified as implemented and proposed as final
  (`docs/hashing.md` section 9, `DESIGN.md` Appendix A row 52); it awaits the owner's
  confirmation of decision 38.

### Step 3. Importer (`crates/vlean-import`)

Done 2026-11-17; results in `DESIGN.md` section 11.1, reports in `docs/reports/`.

- [x] lean4export 3.1.0 to addresses, infos, axiom sets, and the declaration DAG; pins recorded.
- [x] Runs on `Init`, `Std`, `Lean`, and Mathlib (739,452 declarations, 8 minutes, nothing
      unresolved).
- [x] Axiom sets agree with Lean on 200 of 200 sampled Mathlib theorems
      (`scripts/check_axioms.py`; one `#print axioms` caching bug found in Lean itself).
- [x] With names in addresses, no two declarations of `Init` or `Lean` share an address. (The
      Mathlib report in `docs/reports/` predates the change.)
- [x] Nested blocks: measured that withholding their addresses would cost 10% of `Init` and 46%
      of `Lean` (`Lean.Syntax` via `autoParam`); they are hashed provisionally (decision 38).

### Step 4. Rule catalog v0 (`docs/rules.md`)

Done 2026-11-17.

- [x] Base calculus: stores, structural relations, the judgments, level case-split certificates
      (decision 35), snoc-cell arrays (decision 36), admission, batch boundary, per-rule soundness
      against lean4lean, coverage review against the C++ kernel.
- [x] Independent review: no soundness counterexample; its points are folded in.
- A3 supplies the paper context-extension argument and records the remaining injectivity and
  inductive environment obligations in `docs/rules.md` sections 4 and 7.

## In progress

### Step 5. Tracing kernel and measurements (`crates/vlean-trace`)

The tracer is a function-by-function Rust port of Lean's official v4.36.0 kernel, whose sources are
copied in `third_party/lean4-kernel` (decision 18, revised by the user). `crates/vlean-trace/PORT.md`
maps C++ functions to Rust ones and lists the deviations.

- [x] Port of `level.cpp`, the expression layer (`instantiate`, `abstract`, local context),
      `type_checker.cpp` (inference, `whnf`, lazy delta, definitional equality, iota, K-like
      reduction, structure eta, projections, quotients, Nat and String extensions, proof
      irrelevance, unit-like types), and the declaration checks.
- [x] Port of `add_inductive_fn` for non-nested blocks; generated inductive, constructor, and
      recursor values are compared with the export.
- [x] Per-declaration rollback of scratch terms (memory: `Init` peaks at 0.74 GB).
- [x] `--opaque-theorems` with a retry that counts declarations needing theorem unfolding.
- [x] `Init`: 57,942 declarations and 604 inductive blocks, 0 failures, theorems opaque, every
      generated recursor identical to Lean's. `Lean` (with `Std`, before inductive admission was
      ported): 164,648 declarations, 0 failures, theorems opaque.
- [x] Mathlib with theorems opaque: measured on the full pinned export (section 14, question 1).
- [x] Port `elim_nested_inductive_fn` and compare restored constructor and recursor exports.
- [ ] Differential tests against the official checker on the `lean-kernel-arena` suite, including
      the proofs that must be rejected. Status 2026-11-18: the must-reject part is covered for
      inductive admission only, by hand-built bad declarations rather than the arena suite
      (`DESIGN.md` section 11.14): 33 declarations the kernel rejects and one positive control,
      attempted with test-only lenient port switches, and 26 forged certificates; neither trusted
      checker accepts a certificate for a rejected declaration. The arena suite itself is not
      used yet.
- [ ] Measurements, once A2 emits rule instances, on `Init`, `Std`, and Mathlib, one batch per
      module: rule instances per rule and per module; store rows per store; interactions per row
      and per batch; certificate growth without `DefEq` transitivity (open question 7); share of
      boundary hashing (open question 3); largest Nat literals (open question 9); number of
      universe parameters split by level certificates. Write them into `DESIGN.md` section 8.12.

**If it fails**

| Finding | Consequence |
|---|---|
| Mathlib needs theorem unfolding in more than a handful of places | decision 6 (statement-only theorem addresses) is in question. Report to the user with the count and the affected declarations. |
| Certificates blow up without transitivity | design a restricted transitivity rule (open question 7) |
| Boundary hashing dominates | larger batches, or the serialised hash (alternative 9) |

## Next run (started 2026-11-18)

Goal, decided by the user (decision 55): K proves all of `Init` with real proofs aggregated to
one root, K covers all of Mathlib (every declaration emits a certificate that replays), and the
recursion and aggregation work of phase B is under way.

The owner started steps 1 and 2 for `Init` on 2026-11-18.

**How the run works**

- One worker at a time, in the single checkout (user, 2026-11-18). Long scans and proofs run in
  the background while a worker works on the other track, as long as they fit in 30 GB together.
- Each step: a self-contained brief (design references, acceptance commands, a regression
  baseline, the only acceptable stop conditions); the coordinator runs the acceptance commands
  itself; an independent reviewer reads every change to trusted code at a commit hash; the worker
  resolves the findings; then commit, and record results in `DESIGN.md` and here.
- Regression gates for every step: the workspace tests in release mode, the 1,022 blocks of the
  pinned `Std` scan through both checkers, and the current `Init` certificate corpus.
- Decisions the coordinator takes during the run go into Appendix A as its own, and are reported
  to the user. A finding from "Findings that would change the design" stops the run.
- Disk: 6.3 GB were free at planning time. The user allowed deleting what is no longer needed
  (caches, `target/debug`, the superseded `target/init-certificates-v1`; `init-certificates-v9`
  once a current corpus replaces it). Never `cargo clean`: `target/` holds non-cargo data.
  Nothing outside `/root/vlean` is deleted.

**Defaults, shown to the user in the plan**

- Mathlib declarations that need theorem unfolding are counted, listed, and skipped (decision 6
  stays).
- No `DefEq` transitivity rule (decision 16); if certificates need one, report the measurement.
- Recursion stays at arity two. If the real link does not fit the leaf preset, derive parameters
  with the backend's soundness calculator and record them.
- Out of scope: production parameters for 198 AIRs, the rule DSL, GPU proving.
- The git stash "SWIRL kernel throughput benchmarks and reports" is left untouched.

**Order**

- [x] **1. Free disk space.** Removed the debug build, superseded v1 corpus, and unused scratch binaries. Kept the v9 and Std corpora.
- [x] **2. Coverage harness and baselines (coordinator-approved scope).** Full default
      `Init` scan and raised-cap estimate from a partial sample through index 41,023.
      Higher capped indices lack a representative sample. Full Mathlib opacity check,
      2% emission shard at both caps, and 200 AIR checks complete (section 11.15).
      Full Mathlib emission is deferred until accelerated Nat operations and quotients have rules.
- [x] **3. Recursion fit check.** The 199-AIR K fit the leaf preset on two Init batches (2.03 GiB peak), and the two-child second level fit at the internal height limit (section 10.4).
- [x] **4. Remove `prims`.** K exposes the import chain and export root. Eight primitive addresses are pinned in its constraints (decision 22, section 8.10).
- [x] **5. Nat literals** (C2). All 15 pinned kernel accelerations have certificate rules,
      including 13 additions. The importer rederives all 20 primitive addresses. The Init
      replay and AIR control recovered nine units. Before the final typing guard, the replay-only
      Mathlib shard 0/50 recovered 60 declarations relative to `331e1aa`.
      Section 11.16 records the rule costs, seeded sample and recursion fit.

The coordinator moved step 9 ahead of steps 6 to 8 after the step 5 cap retries (decision 64).

- [x] **6. String literals** (C2). The equality, iota and projection rules authenticate the character list.
      Measured at `d26a534`, all 17 previously refused Init units replay and pass AIR at default caps (section 11.20).
- [x] **7. Quotients** (C2): admission of the quotient package and `quot_reduce_rec`, with a
      separate soundness review and adversarial certificates. Section 8.13 records the single-deletion tests for both groups.
- [ ] **8. Remaining `Init` failure classes** from step 2, largest first (this closes "General
      non-nested admission" in C1). **Done when** the `Init` scan has no failure and the AIR
      debugger accepts the whole corpus.
      The structure-eta recorder now uses the certified family. All eleven original Init failures replay and pass AIR (section 11.19).
      G4 samples the remaining resource limits at raised caps and records separate
      recorder and cut-search deadlines in DESIGN §10.23. The whole-corpus AIR
      debugger gate remains open.
- [x] **9. Recorder cost.** Rule rows fell 68.6% on 37 paired raised-cap diagnostics and 34.6% / 27.4% on prior default Init / Mathlib successes. Section 11.17 reports replays and 100 ms worker-memory samples (6,958 of 11,858 Mathlib successes).
- [ ] **10. Mathlib failure classes**, largest first. **Done when** every Mathlib declaration
      emits and replays, or is on a list with its cause (theorem unfolding, or too large for one
      proof with its measured size).
- [x] **11. Judgment-entry proposal.** G0 specified and independently reviewed the
      proposal in DESIGN.md section 8.14 (decisions 92–94). Sections 10.21–10.23
      now cover the implementation, the verified split theorem and the focused
      Init measurements. G5 below owns the independent series review.
- [x] **12. Link** (B1). The 46-AIR implementation of section 10.5 verifies real K proofs for empty, singleton and multi-export batches. Section 10.6 lists the AIR checks exercised by the fixtures and their coverage limits.
      Section 10.6 records the largest single certificate proved (700,826 rule rows and 93,761,814 padded cells), the two larger K attempts that reached the 14 GiB cap, and the measured 295,448 live query rows for two leaf-preset children. Step 14 owns the remaining measurements and B2 capacity check.
- [x] **13. Join** (B2). Both 45-AIR keys fit the internal preset at 100.10797 bits.
      The recursive VK and its pre-hash reproduced over itself. J0 authenticates each
      link's actual K cache. Unary lifts with an empty path preserve both roots.
      Section 10.13 records the Init measurements, mixed depths in both orders,
      four-batch native closure, must-reject fixtures and all 940 single deletions.
- [ ] **14. Decision 63 sizing measurement.** Phase B3 replaced the planner and native
      verifier part. B1/B2 measured the current recursion keys. An exclusive high-memory
      K proof near one million rule rows and its pass-through, link and two-child measurements
      at the selected budgets remain open. The earlier K candidates reached 14 GiB.
- [x] **15. Multi-batch root.** Replaced by the B4 demonstrations on selected Init declarations.
- [x] **16. Independent review.** Replaced by B5 (DESIGN sections 10.16–10.17).
- [ ] **17. Full `Init` root.** B4 estimated partitions and proved selected declarations.
      Proving every batch, checking each export root and checking a sample theorem against
      the composed root remain open. The root is provisional while decision 38 is open.
      Section 10.23 estimates the reachable strict root from bounded measurements.
- [ ] **18. Mathlib sample.** Remains open beyond phase B. Run the AIR debugger and real
      proofs on a sample and on the largest declarations that fit, and document the
      command to prove all of Mathlib.

Steps 12 to 16 need nothing from steps 5 to 11 and may be brought forward while a long scan
occupies the kernel track.

Phase B started on 2026-11-19 on the user's go-ahead. It replaces steps 14 to 17
of “Next run”.

## Judgment entries and recorder engineering (G0–G8, started 2026-11-20)

G0 specifies intermediate entries in DESIGN.md section 8.14. The following are
acceptance gates for implementation. Named test filters and the focused driver
are deliverables of their respective steps. Check that each filter actually runs
its fixtures. Use existing records plus bounded, named retries. Do not run a
full Init proof or a multi-hour scan.

- [x] **G1. Hashing, certificate and native replay.** In `crates/vlean-hash`
  add vectors in Rust and independent Python. In `vlean-cert`, `vlean-refcheck`
  and the field catalog implement ordered mixed boundaries, structural open-term digests
  and exact local provider lookup. Name replay boundary fixtures `judgment_boundary`
  for the G5 check. Exercise old declaration-only inputs.
  Run `cargo test -p vlean-hash -p vlean-cert -p vlean-refcheck` and
  `python3 crates/vlean-hash/vectors/check.py crates/vlean-hash/vectors/vectors.json`. Done when all five kinds round
  trip, closed declaration vectors agree byte for byte and replay rejects the
  local invalid certificates in section 8.14. Replay must accept different local
  ids across pieces, duplicate carried-type rows, same-level variables with
  distinct carried types, and repeated occurrences of one variable.
  The native gates and the release regression passed (DESIGN §8.14.4).
  For decision 95, the existence of an equivalent ordinary single-store
  certificate is open when one address has different valid interfaces.
  The coordinator recorded this representation question separately from G1 acceptance
  (DESIGN §§8.14.3, 14 question 24 and Appendix A decision 96).
- [x] **G2. Kernel boundary.** Implement constrained bindings, multiplicities,
  stores, rank checks and tree input selection in `crates/vlean-circuit`. Rebuild
  the four key pins through the existing recursion pipeline. Run
  `cargo test -p vlean-circuit judgment_boundary` and
  `cargo test --release -p vlean-circuit judgment_piece_proof -- --ignored`.
  Done when valid mixed and judgment-only batches prove, AIR mutation tests
  reject each bad local binding even with recomputed hashes, and recursive
  key generation and fit are measured for the updated K and its parents.
  Check that K accepts each positive piece and refuses each local negative exactly when reference replay does.
  Require the four G1 positive identity fixtures under K, the positive and
  negative Prop-family seal pair, and rejection at each closed hash use site. Check a locally admitted slot
  below, at and above its export provider rank, including inside a closed
  subtree of an open operand. Exercise the bridge if implemented, recording
  separate closed and open hash row costs. Check unrelated judgment imports
  and exports alongside direct, staged and nested block admissions.
  Completed 2026-11-21. Four production K piece proofs verified. All four
  key pins reproduced, and a reference K proof passed through L, J0 and J.
  The boundary suite passed 37 tests and the isolated release workspace passed
  513. DESIGN §§8.14.5 and 10.21 record the constraints, mutation coverage,
  declaration-only cost change and per-occurrence measurements.
- [x] **G3. Cut and compose.** Extend `vlean-trace`, `vlean-plan` and
  `vlean-verify` to materialize dependency-ordered pieces, replay, cost and
  schedule them, resume jobs by their real inputs, link to the actual before
  tree and prune temporary entries. Place blocks in batches without judgment
  boundaries. Export all declaration dependencies of a judgment import before
  its consumer. Cost Rearrange with the actual retained-item count, paths and
  padded cells; record fit and split a pruning job if necessary. Recompute
  the final declaration manifest.
  Assert that pieces cut from one recorded declaration import the same core for
  every shared declaration address. This is a planner invariant. Budget the open-expression DAG, closed bridges, opening rows and compressions with per-table padding (decision 98). DESIGN §10.21 gives opening widths and samples at 1, 8, 16 and 32 local domains.
  Run `cargo test -p vlean-plan -p vlean-verify` and
  `cargo test --release -p vlean-plan judgment_split_e2e -- --ignored`.
  Done when lowering the budget forces several K proofs for a small declaration,
  their Link and Join proofs compose from E, Rearrange drops all judgment leaves
  and the default native verifier accepts the theorem. Check mismatched before
  openings, interrupted jobs, strict-publication and conditional-policy negatives.
  Compare all three core fields to the unsplit result for every split
  declaration. Glue the cutter’s pieces back into a certificate and replay each glued admission. Include disjoint local stores, different slot ids for one imported core, and a rank shift. Include a polymorphic cut mentioning a universe parameter,
  a definition, a cut in a theorem statement and a theorem whose imported
  Check region uses an axiom. Verify its final axiom set.
  Completed 2026-11-21. The four-piece idProof transition verified from E
  with one declaration-only leaf. A second real proof verified idProof
  between two ordinary admissions. All 24 saved small Init recordings
  passed at three budgets. The isolated release workspace passed 525 tests.
  DESIGN §10.22 records both strict roots, native verifier outcomes, revised
  costs and the separately proved mid-sized pieces. [Acceptance and review dispositions](docs/reports/reviews/g3-dispositions.md).
- [x] **G4. Focused demonstrations and strict Init count.** Add a repeatable
  `scripts/judgment-split-demo.py` driver using the G3 pipeline. Run
  `python3 scripts/judgment-split-demo.py --small --strict` and
  `python3 scripts/judgment-split-demo.py --indices 22756,26605,13263 --strict`
  (injEq and two default-cap hits). Use the executable planner’s separate
  `--record-rows` and K `--rows` budgets. Select a dependency closure from
  E or extend a proved strict base, compose the extension and audit the whole
  resulting manifest with `--strict-publication`. Verify target membership
  because a strict plan can exclude an unavailable unit. DESIGN §10.22 gives
  the focused command and the measured small-piece costs. Record caps, piece rows, padded cells,
  peak memory, deadline failures, prune item counts and fit, proof stages and verification outcomes.
  Choose further retries by how many dependents they unblock. Run
  `python3 scripts/judgment-split-demo.py --count-strict` on the saved
  per-unit dependency graph and updated outcomes, recomputing readiness and fit
  after repacking under the new slot and block constraints. Close over every public member,
  counting declarations once, from E without assumptions. Report the resulting
  evidenced count out of 59,979 against S2's 37,397 and S3's first-pass 37,664.
  Keep sampled extrapolations, untried units, units with replay/fit evidence
  and actual joined proof coverage identifiable. Done when the end-to-end small
  example verifies, each targeted hard case has a measured result or identified
  limiting operation, and DESIGN.md records the strict count, inputs and delta.
  Completed 2026-11-21. All three targets verified from E under the current
  proof keys. Of 59,979 Init names, 4,051 have closed replay and fit evidence,
  including 3,911 names from earlier S3 recordings replayed and costed with
  the current kernel. The conditional projection is 50,694 (Jeffreys 95%
  predictive interval 46,304–52,149, uniform-prior sensitivity 45,337–51,881).
  It assumes first-pass successes still fit, 240 s recording and 120 s cut search.
  The two strict roots contain 1,683 distinct names actually proved and joined
  from E. The recalibrated G4 draw gives 5,303 proofs, 60.11 proof hours and
  84.06 h overall (earlier 62.05 / 85.99 h). Applying the packed-layout
  multipliers directly gives 6,202–6,926 proofs and 99.13–108.74 h overall.
  DESIGN §10.23 gives both denominators and their limits.
- [x] **G5. Independent review.** Review the committed implementation against
  sections 5.1, 7.4, 8.14 and the rule and hashing catalogs. Re-run
  `cargo test -p vlean-refcheck -p vlean-circuit judgment_boundary` and the G3
  forced-split command. Inspect proof pins and reproduce the G4 count from its
  saved inputs. Done when the review is archived in `docs/reports/reviews/`,
  every finding has a fix or a written disposition, and the recorded acceptance
  commands reproduce the claimed coverage.
  Completed 2026-11-21. The independent build reproduced the G4 count,
  the G3 forced split and all three strict openings. The circuit negatives
  now exercise the reviewed relations. All eight full serialized keys match
  the G4 build. [G5 dispositions](docs/reports/reviews/g5-dispositions.md)
  and [G4 verification dispositions](docs/reports/reviews/g4-verification-dispositions.md).
- [x] **G6. Recorder search.** The coordinator started G6 before G5 closed
  because its implementation changes only the untrusted recorder. Measure the
  port decision and rebuild for all 17 G4 recording deadlines. Each must finish
  within 240 s or have a measured limiting operation. Replay every new result
  against the pinned export with equal core, classify its K fit, and compare
  time and rows on the 24 saved small recordings and six G4 controls. Explain
  increases above 5%. Pass recorder, replay and K negative tests. Archive both
  independent reviews and their dispositions. Publish the three strict counts,
  their deltas, planning cost and remaining limits in DESIGN §10.24.
  Completed 2026-11-21. Sixteen of 17 formerly timed-out declarations now
  record and replay with equal cores. Seven fit whole and seven split. Two
  reach the cut deadline. Unit 3679 reaches the recorder size limits. At raised caps the
  verifier recorded 2,455,939 rows in 50 s at 6.39 GB peak, replayed equal
  cores, and exhausted the separate 8 GiB cut scope. All 30 control recordings match the earlier bytes.
  The evidence floor is 4,071 (+20), the conditional projection is 52,316
  (+1,622, Jeffreys 95% interval 47,107–53,970), and 1,683 were actually
  proved and joined from E (+0). One donor draw gives 9,111 proofs. Resampling per stratum gives
  6,512–11,905 (median 8,669), about 97 proof-hours (75–124) and about
  127 h end to end (roughly 100–160), including 8.21 h of additional planning.
  [Measurements](docs/reports/recorder-search/results.md),
  [count](docs/reports/judgment-split/count.json) and
  [review dispositions](docs/reports/reviews/g6-dispositions.md).

- [x] **G7. Kernel-order equality emission and whole-unit census.** Audit equality
  and reduction against the vendored kernel, implement recorder-only corrections,
  pin row counts for 3679, 4055 and a formerly memory-exhausting unit, and explain
  outliers using port counters and native timings. Replay every new certificate
  against the pinned export and match all three core fields. Pass recorder, replay
  and K suites, sample K constraints on the seven requested units, and attempt an
  unsplit proof of 3679 within 10,240 MiB and 15 minutes. Preserve all eight key
  files byte for byte and retain the three strict G4 proofs. Repeat the bounded
  two-pass census of 58,547 units within three hours and 20 GB. Use 240 s,
  3,072 MiB and 2,097,152 rows first, then 900 s and 12 GiB with a raised
  row cap. Report exact remaining indices at timeout. Measure one 120–150 million cell unsplit proof under 20 GiB.
  Publish before/after distributions, native timings for the largest 30, key
  ceilings, whole-unit and dependency-closed RAM thresholds, blockers, calibrated
  strict counts and cost models including 192 GB batching. Record the design and
  audit, archive both independent reviews, and dispose of every finding.
  Completed 2026-11-22. All 58,547 units were attempted. The 58,546
  successful recordings replayed with equal cores and have measured K layouts.
  Among recorded units, 4411 leads with 1,885,335 rows and 485,083,524 cells. The RAM
  model gives 53,513 MiB for every recorded unit whole, covering 59,977
  of 59,979 names from empty after closure at both 64 GB and 192 GB. Unit
  48690 hit the 12 GiB certificate-emission limit. A count-only run completed
  6,656,030 rows, the largest count in Init. Its estimated unsplit RAM is 207 GB.
  The census took 1 h 51 min including pilots. Unsplit K proofs verified for
  3679 and the 130,460,776-cell calibration. All ten sample constraints and
  six row pins passed, as did 368 tests. All eight serialized keys matched
  f543221. The G4 strict roots again verified the three target openings.
  [Census and strict forecasts](docs/reports/init-row-census/report.md),
  [final review](docs/reports/reviews/g7-final.md),
  [review dispositions](docs/reports/reviews/g7-dispositions.md).

- [x] **G8. Estimate machine RAM for Init with judgment splitting.** Unit
  4411 was split into 21 pieces, proved, and strictly verified from empty.
  The complete 48690 witness and all 105 pieces replayed. The owner chose
  sizing over proving. Ten K pieces were already verified when the run was
  stopped. The whole declaration has no composed proof. The practical host estimate is
  32 GB. 89 of the 94 other theorems have a replayed plan within 150,000 rows and
  a modeled 10,240 MiB per piece. The overall deadline interrupted one search and
  left four units unattempted. The non-proving planner tests passed and all eight
  keys matched.
  [G8 measurements](docs/reports/judgment-split/g8/report.md),
  [independent verification](docs/reports/reviews/g8-independent-verification.md),
  [dispositions](docs/reports/reviews/g8-verification-dispositions.md).

Open follow-ups

- [ ] Measure a packed K batch of at least one billion padded cells.
  The 64 GB estimate also needs a measurement near its modeled 511-million-cell
  batch size. The largest timed K had 130.46 million cells at stacked width 8.
- [ ] Measure a Link with about 3,000 imports and a representative export count.
  The unvalidated 192 GB scenario for 55,463 names gives
  150–270 proofs, 11–19 proof-hours and 19–28 hours overall. The all-reachable
  point model gives 177 proofs and 12.5 / 21.6 hours for 59,977 names.
  It charges 41–70% of summed singleton cells (1.70 vs 2.88 billion at the
  peak), fills RAM without headroom, assumes up to 3,149 imports and 7,277
  exports against a G7 measured Link of 303 and one, and extrapolates RAM
  and K time per cell 13 times beyond calibration. G8 reached 1,092 imports
  and 762 exports (independent maxima); 3,000 imports remain unmeasured.
- [ ] Reduce recording time on the recovered units. G7 measured their
  recording times and reduced rows. Further runtime work remains open.
- [ ] Reduce recorder memory for the 48690 surrogate proof to the 12 GiB
  private limit. Full recording peaked at 16.02 GiB private and 16.53 GiB
  for the scope including its loader. The cutter peaked at 12.17 GiB RSS.
  A standalone 16 GB host has 10.90 GiB after the 4 GiB reserve, so both
  preparation steps still exceed its allowance.
- [ ] Obtain a composed proof for 48690 if proving resumes. Ten K proofs exist.
  The remaining 95 K proofs, authenticated Links, Join/Rearrange and native
  verification of the declaration transition are open.
- [ ] Complete ordinary-worker cut plans for the five outstanding theorems.
  The survey deadline interrupted 38970 and left 38992, 19303, 19360 and
  22756 unattempted.
- [ ] Re-cut the 96 oversized units for a larger K budget and measure the
  resulting piece count and padded cells. The 55 GiB scenario is an estimate.
- [ ] Measure Link and Join at 16 threads, including the Join cost per K leaf.
  The available 4411 composition timings used eight threads.
- [x] Investigate cut search on 3566 and 7993. Both now replay in three
  ordinary-budget pieces. Unit 3679 fits whole with G7 emission.
- [ ] Evaluate the multi-binder witness proposal and the comparison-order
  question in DESIGN §14 items 25–26.
- [ ] A strict `Init` root run is the owner's decision. No run is planned.

## Phase A. One theorem, end to end (naive)

**Goal.** A kernel proof, natively verified, for a small inductive-free Lean file: for example
`theorem id' : ∀ (A : Prop), A → A := fun A a => a`, plus definitions that need delta reduction,
a `let`, universe-polymorphic constants, and an axiom. Test files go in `tests/lean/` with their
lean4export output.

### A1. Certificate format v0

Done 2026-11-17: `DESIGN.md` section 11.2 and `crates/vlean-cert`. Seven codec tests pass;
`cargo clippy -p vlean-cert --all-targets -- -D warnings` is clean. Codec decoding checks format
and byte limits (certificates carry no version since 2026-11-18, `DESIGN.md` Appendix A row 53);
derivation validation remains A3. Opus 5.5 review found no blocker to
closing A1; its schema gap was resolved by the first A2 item, with wire semantics clarified in
section 11.2.

- [x] Define the format and record it in `DESIGN.md` section 11: per batch, the expression, level,
      and array stores (with identifiers assigned as in section 8.4), the slots (kind, `u`, type,
      value, imported or admitted, name digest), and the rule instances as a flat list of
      `(rule name, field values, rank)`. Naive encoding: JSON for inspection, bincode for size;
      no compression.
- [x] Reader and writer in a small crate `vlean-cert`, shared by the tracer, the reference
      checker, and trace generation.

### A2. Tracer emission (base calculus)

Schema prerequisite done 2026-11-17: `docs/rules.md` section 14 specifies 98 rule schemas and
four import info schemas; `docs/rule-fields.json` is embedded by `vlean_cert::schema` for all
consumers. Fourteen certificate tests pass (seven codec, seven schema); Clippy and formatting are
clean. Opus 5.5 review found no blocker; digest-row layout is tracked for A4 and both field
inventory tables are checked against the shared schemas. The first rule-emission item is also
done: `TypeChecker::new_recording` emits scoped, declaration-local catalogue rows (`DESIGN.md` section 11.3, `PORT.md`). Nineteen integration tests
check typing, all base equality forms, reductions, level case splits, structural families,
premise identity/order, operation scopes, declaration checks, binder side conditions, and shared
DAGs. Five tracer unit tests and all fourteen certificate tests also pass. Opus 5.5 review kept
the emission item closed; follow-up fixes validate each row's scope, check reductions against
the port, memoise structural facts, and discard failed sign attempts. Formatting is
clean. Tracer Clippy passes with only the existing `needless_range_loop` and
`wrong_self_convention` warnings allowed. Batch certificate emission remains below.

- [x] Before emission, specify every rule's field names/types in `docs/rules.md`, including
      anonymous intermediate node/array ids, expanded rule families, fixed premise-rank indices
      (including constant facts), and per-kind import info-field schemas; share this specification
      with A3 and trace generation (`DESIGN.md` section 11.2).
- [x] Instrument `vlean-trace` so that every successful step emits catalog rule instances:
      `infer_*` and `check` to `Check` and `Infer` rules; `whnf_core` and `unfold_definition` to
      `Red` steps; the branches of `is_def_eq_core` to `DefEq` rules; reconstructed sort/constant
      equalities and standalone level comparisons to level rules (the port's direct Levels calls
      remain uninstrumented); `instantiate`, `abstract`, and `instantiate_lparams` to
      structural facts.
- [x] Discard failed branches: record into a buffer and truncate it when a branch fails.
      Done 2026-11-17: nested checkpoints in `emission/rollback.rs`, with journalled cache and
      metadata restoration and suffix-only snoc-index cleanup. Errors and false alternatives
      discard speculative state; successful child attempts remain rollbackable by their parent.
      All 38 tracer/certificate tests pass, including failed declarations/helpers, low-level
      structural failures, equality/level alternatives, overwritten metadata, retries, nested
      outcomes, and preservation of existing witness allocations. See `DESIGN.md` section 11.3.
- [x] Map the kernel's free variables to vlean's `fvar(d, A)` when they are created, with `d` the
      `fvb` of the term being opened (or of both terms, for rules that open two).
      Done 2026-11-17: immutable typed descriptors in `emission/fvars.rs`, centralized exact-bound
      opening, checked carried types and overflow, explicit ambient registration, and journalled
      rollback. No kernel-index fallback. All 44 tests pass (25 emission, 5 tracer unit, 14 cert);
      formatting and scoped Clippy pass. See `DESIGN.md` section 11.4 and `PORT.md`.
- [x] Ranks: judgments use one plus the maximum of the premises; admission ranks also exceed
      the previous admission rank, so independent declarations remain ordered.
      Done 2026-11-17: `Recording::admit_declaration` records all four base admission forms,
      publishes constant facts at their admission rank only after success, and journals metadata
      and the ordering bound. All 53 tests pass (32 emission, 7 tracer unit, 14 cert); premise
      checks verify exact rank assignment and nonzero constant-fact providers. Overflow, failed
      admission/retry, opacity and polymorphic scopes are covered; formatting and scoped Clippy
      pass. Opus 5.5 review kept the item closed; follow-up guards reject arena rollback,
      shrinkage and replacement between admissions, including regrowth with reused handles.
      See `DESIGN.md` section 11.5 and `PORT.md`.
- [x] Steps outside the catalog (iota, projections, literals, quotients, theorem unfolding) mark
      the declaration unsupported; count them per declaration.
      Done 2026-11-17: structured kernel-execution observations in `fragment.rs`, opt-in
      `check_all_with_fragment_report` and `--unsupported-report PATH` JSON output. Kernel
      rejection and unchecked nested blocks are separate statuses; a candidate is not certified.
      Selected successful theorem retries supply their counters. All 64 tests pass (32 emission,
      11 fragment/CLI, 7 tracer unit, 14 cert); formatting and scoped Clippy pass. See
      `DESIGN.md` section 11.6 and `PORT.md`.
      Opus 5.5 review kept the item closed; node representability and dependency closure are
      explicitly deferred to materialization, and report I/O errors are diagnosed with exit 2.
- [x] Before `Init` emission, measure recorder time and row growth on shared DAGs and nested
      binders; structural memoisation, indexed snoc interning, and checkpoint-based witness
      rollback are implemented; measure declaration-wide undo-journal peak memory and cloned
      memo-key/scope allocations as well as witness sizes. Include repeated `fvb`/carried-type
      traversals at recursive inference, operation entry and row-scope validation (potentially
      size times depth), and retained kernel arenas across admissions. Large-library budgets
      remain open.
      Done 2026-11-17: opt-in `recorder-metrics` and the release `recorder-profile` example;
      60 raw samples cover shared DAGs, nested binders, repeated carried-type walks and
      retained batches with shared/distinct parameter scopes. Rows are linear on the tested
      DAG/binder families; traversal visits grow faster. Journal capacity/payload and transactional
      memo-insert key clone volume are measured separately from requested heap bytes. Lookup,
      row and checkpoint scope copies are only included in aggregate allocation/heap totals;
      scope length is at most one. Opus 5.5 review kept the measurement item closed; wider scopes
      and clone attribution remain explicit planner/optimization follow-ups. See
      `docs/reports/recorder-profile.md` for methodology, raw data, chart and limits.
      All 64 default tests and 66 feature-enabled tests pass; formatting and scoped Clippy pass.
- [x] Implement v1 certificate materialization and frozen boundaries; emit certificates for the
      Phase A test files and selected Init fixtures, and record a bounded full-export scan.
      Done 2026-11-17: scoped wire stores, computed attributes/hashes/axiom sets, explicit
      inductive/constructor/recursor import-only interfaces and strict `vlean-certify --export`
      batches. Phase A emits 10 exports; the selected Init fixture emits 5. The 59,979-declaration
      scan wrote 16,866 independent conditional certificates (6.19 GB), all passing codec and
      field-shape readback only. Opus review found no materializer soundness bug, but rejected
      closure of the original broader Init-coverage item; the following item records its subsequent completion.
      See `DESIGN.md` section 11.8 and `docs/reports/certificate-emission.md`.
- [x] Emit certificates for the inductive-free declarations of Init, with eligible block members
      as explicit conditional imports. Define the target set independently of recorder error text;
      distinguish extension requirements, recorder defects and resource limits.
      Triage the 8,485 level, 4,057 type-disagreement and 4,092 instantiation failures before or
      alongside A3; incorrect recorded types are potentially relevant to witness/rule correctness,
      not merely coverage. `InitRecorderFailures.ndjson` and ignored success regressions reproduce
      `OrElse.recOn`, `HAnd.noConfusionType`, `Std.Rci.size.eq_1` and `compareLex.eq_1`; the ordinary
      port accepts the fixture. Fix these and validate affected rule instances, then enable the
      regressions. Revisit the 1,298 row-limited declarations with explicit budgets. Bind consistent
      interfaces across batches, reject conflicting changes, validate all reachable node kinds
      including unfolded bodies, and require admission providers or eligible explicit imports;
      propagate failure when neither is available.
      Done 2026-11-17: Closed against the operational target set of decision 44, a draft choice
      awaiting the owner's confirmation. This target excludes 639 kernel candidates whose kernel
      path needs projection or literal nodes that certificate v1 cannot carry (386 by unfolded body,
      253 by import interface); 28 nevertheless emit. Three of the four named regressions are
      enabled; `Std.Rci.size.eq_1` remains an ignored success test, reclassified as such an
      extension requirement and not fixed. The measurements show full coverage of that predicate,
      not of every base-derivable declaration.
      All 22,688 targets emit; 22,758 certificates pass transport, field-shape and exact
      ranked-premise identity/provider/rank auditing. The single uniform v9 scan at
      `682d3feeda480854af8d07954c2b6d66eb6dbef7` uses 1,048,576 live rows per declaration
      and reproduces all v8 certificates byte for byte. Manifest `target/init-certificates-v9/manifest.json`
      SHA-256: `5af8ed36b563d6771a8015f6e6dff9caac2fa868c49954879c4374c38030bb74`; summary `docs/reports/init-certificates-v9.json`.
      Classes: 22,758 emitted, 37,221 outside target, zero resource limits or defects.
      Semantic replay remains A3.

### A3. Hand-written reference checker

Results are in `DESIGN.md` section 11.9. This is a conditional check of the batch against
its declared imports.

- [x] Crate `vlean-refcheck` replays the v1 certificate against `docs/rules.md`: store
      integrity, exact structural and ranked premises, bounded and strictly decreasing
      ranks, admission, boundaries, subject closedness, and structural preconditions.
- [x] Phase A and selected Init fixtures match the importer's commitments. All 22,758
      certificates from the uniform Init v9 scan replay successfully.
- [x] Mutations fail for wrong types, cyclic or out-of-width ranks, missing premises,
      incorrect store data or import bindings, and eta without its domain equality.
      The `exists_true_left` eta row with `d` changed from 1 to 0 fails freshness validation.
- [x] The paper context-extension argument is in `docs/rules.md` section 4. The pinned
      lean4lean audit identifies the `sorryAx` dependencies of subject reduction, unique
      typing, and the environment model. Section 7 records the remaining sort and pi
      injectivity obligations and the unfinished inductive environment model.

### A4. Naive kernel circuit K

- [x] Crate `vlean-circuit`, hand-written AIRs, one per rule (no rule groups, no shared
      interaction slots), on the conventions of `DESIGN.md` sections 8.1 to 8.3: boolean lookup
      counts, multiplicities zero on invalid rows, rank gaps and rank widths range-checked.
- [x] Stores: expression store by arity (nullary, unary, binary, ternary), level store, expression
      and level array stores (snoc cells), slot store.
- [x] Structural relations: `Inst`, `Abs`, `LInst` (with `LInstL`, `LInstA`), array lookup,
      `LSubst`, `LZero`, `LPos`.
- [x] Judgment rules of `docs/rules.md` sections 5 to 8; admission rules of section 9.
- [x] `Digest` AIRs for expressions, levels, and level lists over the Poseidon2 table; import and
      export AIRs (`imports` chain, `exports` tree). Imported block-member addresses
      are conditional commitments; A3/linking must not treat them as content-derived. Track
      providers for imports from failed/unchecked scan declarations before closing a context.
- [x] One 16-bit range table; trace generation from certificates with the spike's generic
      multiplicity filler.

The AIR debugger accepted all 22,758 certificates from the uniform Init v9 scan and rejected
the A3 roadmap mutations. Export commitments agree with the importer. A native smoke proof
of `idProof` verifies with test parameters. The provider audit locates 9,909 checked import
cores and tracks the 8,641 cores outside the scan target. The complete AIR inventory exceeds
the app preset's documented 100-AIR bound. See `DESIGN.md` section 11.10 and
`docs/reports/init-circuit-v9.json`.

### A5. First proof

Done 2026-11-17. The full Phase A batch and four smaller or conditional fixture batches have
verified CPU proofs. The correctness-test parameter profile and per-batch measurements are in
`DESIGN.md` section 8.12.

- [x] Prove the Phase A test files with K on the CPU engine and verify natively.
- [x] Check that `exports` equals the export tree that `vlean-import` and `vlean-hash` compute for
      the same declarations.
- [x] Exercise the A3 and A4 certificate mutations and an incorrect public export root under
      `engine.debug` and in CPU proving. Native verification rejects all 11 malformed-witness
      proofs emitted by the release prover. The pinned CPU prover rejects 13 cases at the LogUp
      sum check before emitting a proof.
- [x] Record rows, columns, interactions, proving time, and proof parameter assumptions per
      batch in `DESIGN.md` section 8.12 as the naive baseline.

**Done when** a theorem from a real Lean file is proven by K, verified natively, its export tree
matches `vlean-import`, and every A3 mutation is rejected by the circuit.

## Phase B. Composition (naive)

Design: `DESIGN.md` section 7 and sections 10.9 to 10.11. The B1 implementation is in
`vlean-link`. The join in `vlean-join` uses B1's single and double path tables.
Sections 10.12 and 10.13 record the two implementations and their measurements.

- [x] **B0. Circuit specification.** Column-level layout of the double path, the item tree and
      the statement AIRs, written into `DESIGN.md` and independently reviewed (Appendix E).
- [x] **B1. Link.** Import openings to the before root; the anchor with its append and fill
      forms; export leaves without a stratum; public roots `before` and `after`.
      Key inventory, Init proof and review in `DESIGN.md` section 10.12.
- [x] **B2. Join.** Replace with one or two children and Rearrange. Both keys match
      the section 10.11 inventories and reproduce the recursive fixed point. Section
      10.13 records the native root check, independent review, proof measurements
      and 257 consecutive recursive lifts at the saturated depth (decision 74).
- [x] **B3. Planner and verifier.** Batches by budget (decision 57), batch order, every root
      and path computed before proving, manifests (crate `vlean-plan`); native verifier for
      one theorem given its address, axiom list, path, the accepted before root and the root
      (crate `vlean-verify`). Section 10.14 records four Init dry runs, the four-batch
      proof of PhaseA, verification of useAxiom, resume and the workspace result.
      Section 10.17 records the independent B3 review.
      B3 follow-ups are complete. Section 10.15 records realistic Init estimates,
      selected plans, exact required premises, verifier opt-in and both native comparisons.
- [x] **B4. Demonstrations.** A library from scratch; a library on a proven root; two
      libraries proved independently on one root and combined by Replace; a Rearrange that
      removes a duplicate. Section 10.15 verifies the base, the independent extensions,
      a theorem that imports from both, and reuse of a link against the old root.
- [x] **B5. Independent soundness review.** Section 10.17 records the reviews of the
      link, joins and native checks against section 7.4 and section 12 item 19. Section
      10.16 traces the stock verifier interface to its pinned constraints.

**Done when** B4's demonstrations verify natively against pinned key commitments.

## After phase B

- **Full Init root.** The six historical plans estimate 31.7–81.8 sequential proving
  hours in strict mode and 44.5–217.3 hours with assumptions. The fastest two use
  the optimistic 700,826-row budget. Even these cover only 32,736 declarations in
  strict mode or 54,180 with 3,265 premises. Completing every declaration and timing
  the resulting root remain open. [Estimates](docs/reports/b4-plan-init.json)
  The user chose strict mode on 2026-11-20 (decision 84).
- **Kernel key sets** for libraries checked with different keys (question 11).
  Deferred by the user on 2026-11-20: one kernel key per tree for now (decision 82).
- [x] **S1. Sponge hashing** for objects and K’s boundary (decision 83).
  The workspace checks passed and all six section 10.15 demonstrations verified
  under the regenerated keys. [Results and pin pairs](DESIGN.md#1018-s1-hashing-revision)
- [x] **S2. Greedy admission batches.** The strict 35-unit prefix proved in one batch.
  A 20-batch root authenticated three theorems, and the full strict estimate
  covers 37,397 declarations in 263 batches. [Measurements and checks](docs/reports/greedy-init-s2/report.md)
- [x] **S3. Reuse derived facts throughout each certificate.** Share positive
  providers across hooks and declarations. The refilled 3,450-unit root verified
  in 12 batches and 29.96 minutes. Strict eligibility of 37,664 declarations comes from
  the scan at `f62ed46`. The closing recorder reconfirmed 8,142 of its 54,474
  successes before the coordinator’s cutoff. The measured refill projects to
  169 batches and 8.79 hours. Slower emission on nine of the ten largest
  measured units remains open. In six runs of unit 44212 the typing shortcut
  never reached native re-inference, ruling it out for that unit. [Measurements](docs/reports/certificate-reuse.md)
- **Cryptographic assessment** of constructor and structured binding and the recursive
  knowledge assumption at arbitrary depth (questions 20 and 23, with the related binding issue in question 22).
- **Padded-cell planning.** Extend S2’s mixed-batch calibration to additional AIR
  distributions. Raised-cap coverage retries on the remaining units are separate
  follow-up work.

## Phase C. Grow the fragment

- [ ] **C1. Inductive types.** Catalog rules (rule catalog v1) for iota, projections, structure
      eta, K-like reduction, unit-like types, and the admission stages of `DESIGN.md` section 8.9;
      review as in step 4; tracer emission; circuits. Target: real `Init` declarations that use
      `Nat`, `Eq`, and structures.
  - [x] **Constructor-free admission.** Check singleton blocks with a sort type, no term
        parameters or indices, and zero constructors. Derive the type and recursor cores in
        the AIR, including the universe shift. Replay and prove `Empty`, `PEmpty`, `False`,
        their recursors, and a definition that uses `Empty.rec` in the same batch.
  - [x] **Occurrence rules.** Record and verify total syntactic occurrence against an explicit
        member array. Exercise member and occurrence witness mutations. See `DESIGN.md` section 11.11.
  - [x] **Direct constructors.** Admit singleton positive-sort and proposition blocks with no term
        parameters or indices and any ordered list of nullary and unary direct-recursive
        constructors. Verify the recursor type and every computation rule, including
        `Nat`, `Bool`, and `True`.
  - [x] **Typed unary fields.** Admit a closed nonrecursive field in the positive-sort slice
        using earlier typing and universe evidence, a block occurrence check, and recursor
        universe instantiation. Verify the one-field structures `NatBox` and `UniverseBox`.
  - [x] **Telescope opening.** Replay ranked Pi-prefix opening with head reduction,
        shared parameter locals, freshness, and substitution. General admission still
        needs to bind these facts to block parameters, indices, and constructor fields.
  - [x] **Block-relative expression digests.** Check self-reference positions and
        external constant addresses over ordinary expression DAGs. General admission
        must bind the hash context to the ordered block types.
  - [x] **Inductive applications.** Check constructor result and recursive argument
        spines against a block member, the shared universes and parameters, and the
        expected number of block-free indices.
  - [x] **Field positivity.** Check block-free domains along a function-valued recursive
        field, with fresh opening and a verified inductive target. The native fixture includes
        a function returning a member of a mutual block.
  - [x] **Admission interval isolation.** Reject concurrent admission intervals with
        overlapping rank ranges and reserve space for an inductive block to check its fields.
  - [x] **Recursor term construction primitives.** Check application spines, array
        concatenation, and dependent Pi and lambda closure over explicit locals.
  - [x] **Dependent singleton families.** Verify staged admission of one type with
        parameters, indices, and one nonrecursive constructor. Native proofs cover
        all members of `Eq`, `Prod`, `And`, `Exists`, and an indexed proposition whose
        constructor field is visible in its result. Derive elimination mode and K.
  - [x] **Recursive singleton fields.** Verify block-free argument domains and the
        exact induction hypotheses and recursive calls for reflexive fields. Prove
        `Acc` and a constructor with two recursive fields in field order.
  - [x] **Ordered constructor lists.** Bind constructors, minors, and computation rules in
        order for a singleton family. Verify `List`, `Or`, and indexed families with
        zero or multiple constructors.
  - [x] **Mutual blocks with exposed telescopes.** Check membership, shared motives and minors,
        cross-member calls, and each recursor's computation rules. Cover mutual trees,
        parameterized families with different index counts, and mutual predicates.
  - [x] **Conversion in type and constructor formation.** Reduce the type telescope and
        check convertible parameter domains and result universes. Keep constructor binder
        opening syntactic.
  - [x] **Recursive fields exposed by reduction.** Check uniform syntax before opening
        the field, and keep its syntactic recursive flag if reduction erases an occurrence.
  - [x] **Axiom dependencies.** Derive the full block's axiom set from its external references
        and bind it to every member's core.
  - [x] **Binder annotations.** Keep original domains for formation and hashing, and strip
        annotations from the locals used to construct recursors.
  - [ ] **General non-nested admission.** Cover additional kernel reductions used during
        type formation.
  - [x] **Literal formation.** Type and hash Nat and String literals in constructor
        types, indices, and recursor terms.
  - [x] **Natural addition.** Check the literal addition used in the constructors of
        `Float32.Model` and `Float.Model`.
  - [x] **Constructor iota.** Authenticate the computation rule and replay reduction at a
        constructor major premise for imported and admitted recursors.
  - [x] **K reduction.** Use the checked K flag, the major type's parameters, and proof
        equality before reducing at a nullary constructor.
  - [x] **Unit-like equality.** Authenticate the constructor's parent and check the
        nullary, nonrecursive structure case.
  - [x] **Projections.** Represent projections in certificates and check dependent fields,
        including the restrictions on projections from propositions.
  - [x] **Structure eta.** Check equality against the constructor expansion and use it
        in recursor reduction.
- [ ] **C2. Literals and quotients.** Nat and String literals, the accelerated Nat operations,
      and quotient reduction.
- [ ] **C3. Nested inductive types** (decision 38).
  - [x] **Native checking.** Derive the temporary mutual declaration, check it, and compare
        the restored members and recursor rules with Lean's export.
  - [x] **Tracing and reference replay.** Record nested expansion and restoration, then replay
        the public admission. The pinned `Std` scan emitted and replayed all 1,022 blocks.
  - [ ] **Certificate checking.** Finalize nested block hashing in `docs/hashing.md` and check
        translation to the auxiliary mutual declaration and restoration in the rule catalogue
        and circuit. Status 2026-11-18: translation, restoration, and the public seal are checked
        in the rule catalogue and the circuit (`DESIGN.md` section 11.13);
        the hashing is specified as implemented and proposed as final (`docs/hashing.md`
        section 9, `DESIGN.md` Appendix A row 52) but awaits the owner's confirmation of
        decision 38, so the box stays open.

## Phase D. Optimize

- [ ] **Rule DSL** (formerly step 6): derive its surface from the hand-written AIRs of A4; crate
      `vlean-dsl` with column and interaction-slot allocation under the degree-3 limit, rule groups
      behind a selector, mechanical enforcement of sections 8.1 to 8.3; generate the reference
      checker and the AIRs, and retire the hand-written ones when they agree on real certificates.
- [ ] Fit a production proof parameter budget for the chosen AIR inventory. Validate its
      security assumptions for registered and active AIR counts, columns, interactions,
      and trace sizes. A4 registered 141 AIRs against the app preset's 100-AIR assumption; since
      the cold-path rules were grouped behind selectors (`DESIGN.md` section 8.13), K registers
      225 AIRs after the Phase D range-table split, within the recursion verifier's limit of 256. The registered K key gives 100.089831 bits at app(24).
- [ ] Planner by budget (rows and interactions per batch) instead of one batch per module. Establish time/heap
      budgets on real supported Init/library batches after materialization; include retained
      kernel arenas, RSS/allocator overhead and safe scope-aware traversal reuse. Measure multi-
      parameter scopes and attribute lookup-key (including cache-hit), row and checkpoint scope
      clones separately from transactional memo-insert key clones. Synthetic
      measurements in `docs/reports/recorder-profile.md` do not set those budgets.
- [ ] Optimizations chosen from step 5's measurements: interactions per row, lazy import binding,
      cheaper digests, hot-table splitting, a restricted `DefEq` transitivity if needed.
      The producer benchmark in `docs/reports/proof-optimization/` covers one retained Init
      certificate and supports two- and four-batch PhaseA publications (DESIGN §10.27). Host-specific builds halved K wall time on the measured AVX2 CPU.
      The producer reuses recursion keys, moves K traces and shares decoded certificate inputs.
      The four kernel re-encodings brought expression-2 from 116 to 39 interactions per row.
      Unit 3679 used 4,180,608 lifted slots, down from 9,915,280. See the per-AIR table and
      the two-run measurements in DESIGN §10.27 and the benchmark report.
      Kernel witness generation now uses canonical request order. The four complete trace digests
      match the canonical baseline at 613886c with 1, 8 and 16 threads. See §10.27 for final measured costs.

      **Coordinator note, 2026-11-25.** The owner deferred three fusions. On 3679,
      69,887 of 95,717 successful premise edges had a single-use provider. The measured
      disjoint edge counts and estimated savings below use the pre-optimization layout.

      - Inlining `inst-skip` into `inst-app` covers 11,633 of 76,950 rule rows (15.12%).
        With 12–16 extra columns and four slots per padded application row, the skip and
        application tables pad to 8,192 and 16,384. The model saves 647,168–712,704
        cells (2.14–2.36%) and 204,800 lifted slots (2.07%).
      - Fusing `red-app` with premise zero of `red-trans` covers 4,733 pairs. With a
        143-column, 38-slot budget, the combined table pads to 8,192 rows. Estimated
        savings are 241,664 cells (0.80%) and 57,344 lifted slots (0.58%).
      - Putting a fresh expression's store row in its producing `inst` row would change
        decision 23's store-ID discipline. The coordinator estimates up to 7% of
        interactions. The retained edge study provides no layout derivation for that estimate.
- [ ] Optimize attempt and rollback search. Live-row caps bound neither time nor total work. Selected
  mode defaults to no cap. The historical 80-certificate audit found 82.7% repeated
  ranked conclusions. `IsLongestMatchAt.sliceTo` had 42,811 ranked rows and 1,179
  distinct conclusions. A separate full scan found 75 unused ranked rows among
  34,808,564 rule rows, a measure of reachability. S3 above addresses conclusion
  reuse across the certificate.
- [ ] GPU proving.

## Milestones

| Milestone | Content | Exit criterion |
|---|---|---|
| M0 Measure | steps 2 to 5 | step 5's measurements written into `DESIGN.md`; theorem-unfolding needs counted on Mathlib |
| M1 Base calculus | phase A | a real inductive-free Lean file proven by the naive K, natively verified |
| M2 Composition — complete | phase B | B4 demonstrations verified under pinned keys and B5 independent review recorded (DESIGN.md 10.17) |
| M3 Inductives | C1, and quotients from C2 | a valid root for a self-contained fragment of `Init` |
| M4 Full kernel | C2 literals, C3 nested inductives | a valid root for all of `Init` and `Std` |
| M5 Scale | phase D, GPU, planner tuning | a valid root for Mathlib |
| M6 Assurance | Lean extraction of rule AIRs and proofs against the rule catalog; optional EVM wrapper | decided later |

M1 can be tested before M3 because kernel proofs are sequents: an inductive type can stay an
import, and the proof is then an honest conditional statement.

## Findings that would change the design

Report these to the user as soon as they appear, with the evidence.

- Multi-provider buses do not work as argued in section 8.2 (decision 8).
- Theorems must be unfolded often enough that statement-only addresses fail (decision 6).
- Some kernel step needs a negative fact, that is, a proof that a term is stuck (the judgment
  set, decision 16).
- A recursion node costs so much that "building on Mathlib costs one recursion node" is not
  practical.
- A soundness problem in any rule, in the cross-batch argument (section 7.4), or in the binder
  discipline (section 8.5).
