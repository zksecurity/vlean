# G4 independent verification

**Verdict: accepted with required changes.**

I found no soundness defect. The trusted crates are unchanged in the G4 range except for a test-only skip. All three strict openings verify from E with my own binary, my own policies and my own address, info and core recomputation. All three cuts reproduce, and each glued certificate replays to the importer's core. The counts reproduce byte for byte. The required changes concern the cost forecast, one weak circuit test and the wording of the projection.

## Scope

- **Worktree:** `/root/.t3/worktrees/vlean/f5871e74-c836838b2a2de44d`, frozen at `e5f66f1`. The range `c377fb6..e5f66f1` has 48 commits.
- **Build:** `CARGO_TARGET_DIR=<worktree>/target-verify`, `--release -j 6`, inside `systemd-run` scopes of at most 10 GiB with swap disabled.
- **Locking:** every proof, verifier, recording, cut and test workload ran under the cross-checkout host lock `/run/lock/vlean-g4-0.lock` (commit `9e2baf7`). I queued behind the other worker's runs.
- **Temporary helpers:** two uncommitted example programs, both deleted afterwards.
  - An importer dump: name, address, info, axiom names, core and syntactic dependencies for all 59,979 declarations.
  - A per-AIR table dump.
- **Mutations:** I applied each deletion to `crates/vlean-circuit/src/judgment.rs` and reverted it. `git status` now shows only `target-verify/`.
- **Raw outputs:** in my scratchpad (`verify/`, `tests/`, `mut/`, `fp/`, `py/`) and `<worktree>/target-verify/fp/`.

## Claims

| # | Claim | Status |
|---|---|---|
| 1 | Three theorems verified from E, axiom bounds, roots of 37 and 1,674 names, union 1,683 | **Reproduced** |
| 2 | 4,051 evidenced / 50,694 projected (46,304–52,149) / 1,683 proved / 37,664 → 40,794 | **Reproduced** (arithmetic and independent re-simulation). Model caveats are under C. |
| 3 | 105 units: 66 / 19 / 17 / 3 / 0 | **Checked against log only** (the saved outcome records). The tally is reproduced. |
| 4 | Overheads 0.77×, 2.25×, 1.53× and the breakdown | **Reproduced** (fresh re-cut of all three) |
| 5 | 1,538 batches, 5,303 proofs, 62 proof-hours, about 86 h | **Arithmetic reproduced.** Not confirmed as an estimate: the packing model under-predicts measured packed cells (finding F1). |
| 6 | G3 findings T1, T2, N1–N4, W1, W2 resolved | **Reproduced** for T1 (tests rerun), N2, N3, W1, W2 and the T2 code path. **Checked against log only** for the T2 useAxiom proof and the N4 measurement. The N1 wording is present. |
| 7 | §7.3 byte-identical; User rows unchanged; rows 73, 76, 78–81 not resolved | **Reproduced** |
| 8 | 526 release workspace tests | **Checked against log only** |

## A. Strict verification (measured)

**Proof files.** The SHA-256 of `final.proof` is
- `f881858e…13dd` for 22756 (`target/g-run/g4/20261121T053119248720Z/22756/proof`);
- `b2cfbf60…d73d` for the joint root (`…/20261121T054632377384Z/26605-13263/proof`).

Both match `verified-again.json`.

**Inputs I built.**
- Openings were regenerated with my `vlean-plan opening`. The 22756 and 13263 openings are byte-identical in JSON to the saved ones.
- Policies were written from scratch. The theorem comes from the unit's name. The allowed axioms are the axiom set computed by my importer helper, not the plan's.

**Exact policies.** Every exact-policy run returned exit 0, `before_basis = "empty"`, `conditional = false`, zero assumptions and a before root equal to E (`[561177320, 1701734769, …]`). Address and info equal my importer's values, and the axiom bound equals the importer's axiom set exactly.

| Unit | Theorem | Axiom bound | Seconds | Peak RSS |
|---|---|---|---:|---:|
| 22756 | `Lean.Grind.Config.mk.injEq` | {propext} | 21.6 | 1.37 GB |
| 26605 | `…splitRevInTwo'_snd._proof_1_2` (manifest batch 8) | {propext, Quot.sound} | 23.0 | 1.37 GB |
| 13263 | `…isLongestMatchAt_iff_isLongestMatchAt_ofSliceFrom._proof_1_2` (batch 7) | {propext, Quot.sound} | 22.7 | 1.37 GB |

**Negative runs.** Each was rejected:
- The same policy with the last axiom removed ({} for 22756; {propext} for the other two): `axiom outside allowlist`.
- The 13263 policy with the 26605 opening: `theorem address`.
- The 22756 manifest and policy with the joint proof: `before or after root`.

**Name sets.**
- The archived `manifest-*.json.gz` files are byte-identical to the live `proof/manifest.json` files.
- Both have `before = ["empty"]`: 2 batches and 37 distinct names, and 9 batches and 1,674 names.
- Every entry's address, info and axiom names agree with my importer (0 mismatches out of 1,711).
- The intersection is 28 names and the union **1,683**.
- My importer cores also agree with all 4,562 rows of `importer-interfaces.json.gz`.

**Labelling.** In `verified-again.json` and `proof-summary.json` the key `"26605"` covers both openings of the joint proof. Unit 26605 is `splitRevInTwo'_snd` and 13263 is `isLongestMatchAt…`. The listing order inside the key can mislead; the content is correct.

## B. Equivalence (measured)

For each saved recording (`…/20261121T053119248720Z/targets/certs/{22756,26605,13263}.bin`) I ran `judgment_cut CERT 250000 --memory-mib 10240 --native` with my binary under a 10 GiB scope. That run does the following:
- replays the source;
- cuts it and measures every piece against the actual padded K tables;
- glues the pieces into one ordinary certificate, replays it, and requires its export cores to equal the source's.

| Unit | Seconds / peak | Pieces (rule rows) | Unsplit → split padded cells |
|---|---|---|---|
| 22756 | 32.6 s / 1.78 GB | 42,634; 177,155 | 86,911,386 → 66,521,396 |
| 13263 | 121.9 s / 2.71 GB | 163,910; 153,905; 231,802 | 114,651,844 → 175,553,712 |
| 26605 | 200.5 s / 3.05 GB | 104,495; 95,269; 192,095; 28,438; 137,124; 52,404; 249,611 | 119,479,664 → 268,937,064 |

- **Determinism.** The cutter is deterministic: pieces, costs, imports, import cores, export cores and export root are field-for-field identical to `unit-*.json`. The only difference is a later-added `small_padding_cells` field.
- **Core equality.** For all three, the glued core equals the source core, and both equal the core my importer computes from the export: address, info and axiom-set digest. All 12, 375 and 311 import cores also equal importer cores. Split and unsplit therefore admit the same declaration with the same core.
- **Limitation.** I compared the native screen's pieces. I did not re-glue the pieces stored inside the executed `plan.json` files. Their equality to the screen rests on the planner's own plan-time glue check and on DESIGN's "all twelve physical piece sizes reproduced".

## C. Count

**Reproduction.** `python3 -I scripts/judgment-split-demo.py --count-strict --check` exited 0 in 8 s on Python 3.14.4. It recomputes `count.json` and `evidence-index.ndjson.gz` byte for byte. I also extracted the model state and closed the graph with my own code.

- All-unmeasured-fail gives **40,794** and all-unmeasured-fit gives **54,515**, both exact.
- Units with mask 0 number 39,432 (40,794 names). Measured failures and their dependents (mask −1) number 5,408 units (5,464 names).
- **Graph check.** For all 58,547 units, the archived syntactic graph equals the unit-level dependencies that my importer helper derives from the export (0 differences).
- **Raw-export check.** In the export NDJSON, the value of `Nat.testBit_two_pow_sub_succ` (expr 257302) reaches `const _private….testBit_two_pow_sub_succ._proof_1_3` (expr 256996, name 22867). That is the only edge from the recorder-deadline unit 3564.

**Propagation, checked by hand** (each blocker failing alone, all others fitting):

| Blocker | Kind | Names blocked | Example path |
|---|---|---:|---|
| 3564 | recorder deadline | 4,623 | A 39-step path ends at `String.toList_copy_take` via `String.take`. |
| 7302 | cut deadline | 142 | `String.Slice.Subslice.isEmpty_toSlice_if` ← … ← 7303 `String.Slice.utf8ByteSize_slice` |
| 18394 | cut deadline | 57 | `…OfSemiring.toQ_natCast` ← … ← `…mul._proof_1` |
| 34333 | recorder deadline | 1 (itself) | — |
| 56673 | recorder deadline | 1 (itself) | — |

### What the numbers mean

- **4,051:** Init names whose units have a current native replay and an actual padded-trace fit, and whose imports are available from other such units back to E. It includes 3,911 names from 17 archived S3 packed certificates: S3 recordings, replayed and costed with today's kernel but **not re-recorded and not proved with today's keys**. This is evidence, not proof. The documents say "replay and fit evidence", which is accurate.
- **1,683:** the union of two verified strict publications from E. These are the only actually proved names. Stated accurately.
- **40,794:** a model, not a measurement. It assumes all 51,892 first-pass-only names still record and fit, and all 3,960 unmeasured capped units fail. DESIGN calls it the "historical modelling basis", which is fair. The brief's "S2/S3 comparable basis" means this.
- **50,694:** the median of a posterior predictive. It conditions on all first-pass successes fitting, on exchangeable Bernoulli outcomes within four strata with Jeffreys priors, and on 240 s recording and 120 s cut search. DESIGN §10.23 says so. **ROADMAP.md:353 drops "conditional"** (finding F4).

### Model audit

**Certainty set.** The 58 ranked units and the 3 targets are removed from the stratum frames, which are sized 24, 157, 1,127 and 2,705. Their outcomes are fixed. This is a standard certainty stratum: the ranked units do not enter the rate estimates, so mixing them with 44 random draws introduces no selection bias in the rates. It does leave possible correlation within a stratum between failure and the number of dependents. Twelve draws cannot test that.

**Re-simulation.** My own simulation over the same masks gives:

| Variant | Median | 95% interval |
|---|---:|---|
| Jeffreys prior, 1,000 draws | 50,789 | 46,191–52,241 |
| Jeffreys prior, other seed | 50,767 | 46,195–52,225 |
| Uniform Beta(1,1) prior | **49,488** | **45,337–51,881** |
| Plug-in rates (no parameter uncertainty) | 51,573 | 51,050–52,104 |

So the interval width is almost entirely parameter uncertainty from 8–12 draws per stratum, which is correctly represented. The prior choice alone moves the median by about 1,300 and the lower end by about 900. With 12/12 in the 2,693-unit "whole" stratum, the posterior is prior-dominated in its tail. The Jeffreys interval is defensible as a Bayesian statement, but it should be quoted with its prior sensitivity.

**First-pass assumption.** This dominates. If first-pass successes failed independently at a rate q:

| q | Median | 95% interval |
|---:|---:|---|
| 0.1% | 49,741 | — |
| 0.5% | 46,820 | 43,845–49,052 |
| 1% | 44,282 | — |
| 2% | 40,545 | — |

Shared ancestors amplify every failure. The documents do not test this assumption on a random sample of first-pass successes. **I tested it.** Under the lock, with my binaries and the same caps (2,097,152 rows, 3,072 MiB, 240 s, 3 workers), I recorded 50 first-pass successes outside every G4 record, chosen with `Random(20261121)` and `Random(20261122)`:
- 20 uniform;
- 20 from the top decile by rule rows (at least 5,862);
- 10 from the slowest 1% of first-pass wall times (at least 6.6 s).

All 50 recorded with **exactly** the first-pass rule-row counts and export roots and fit one K. The largest trace was 14.39 M of the 79.95 M allowed cells. The slowest recording, 43361, took 19.6 s against 80.2 s in the first pass. With 0/50 a Jeffreys bound still allows about 4%. Combined with the deterministic row and root equality and the margin of more than 5× in cells, I consider the assumption well supported. It is not proven.

**Deadline outcomes and load.** The 17 recorder deadlines are treated as fixed failures. I checked when they occurred (`sample.json.gz` load records):
- 15 of 17 occurred in groups started at 1-minute load 2.0–3.6 on 16 cores, with 5 workers. Nine of them came from one group at load 2.3.
- Only 5052 and 7993 ran at load 3.7–9.5, with 3 workers.

So they are not explained by contention. Close calls exist the other way: 4320 took 210 s, 23858 191 s, 7675 190 s and 7298 186 s. Making those four fail moves the median only to 50,497 (46,117–52,088). Making all 17 recorder-deadline units succeed gives 51,695 (46,159–53,507). Load sensitivity is small next to the prior and stratum-rate uncertainty.

**Numbers I would defend:**
- **1,683** proved from E.
- **4,051** with current replay, fit and import closure.
- A conditional projection of **about 50,000 of 59,979, with 95% range roughly 45,000–52,200** under 240 s recording and 120 s cut search with the current recorder. That range covers the Jeffreys and uniform priors.

I would not quote 50,694 or 46,304 to more than two significant figures without the prior.

## D. Costs

**Overheads (measured).** 66,521,396 / 86,911,386 = **0.765**; 268,937,064 / 119,479,664 = **2.251**; 175,553,712 / 114,651,844 = **1.531**. All §10.23 table figures reproduce from my re-cut: Poseidon2 2,465,792 → 4,931,584, 4,931,584 → 29,589,504 and 4,931,584 → 14,794,752; small-table cells 31,028, 239,880 and 130,064; inactive small-table cells 8,578, 62,657 and 37,927 (3,941, 8,663 and 12,272 before cutting); expression rows; declaration imports; open nodes and cells; bridges; opening cells.

**Why 22756 costs 0.77× (measured with the per-AIR dump).** The 248-column `expression-2` table dominates the unsplit trace:
- **Unsplit:** 142,676 live rows pad to 2^18 = 262,144, which is 65,011,712 cells, or 75% of the trace.
- **Split:** the pieces need 22,094 and 129,363 rows, padded to 32,768 and 131,072, which is 40,632,320 cells.

That one table saves 24.38 M cells, plus 0.61 M from `inst-skip`. It outweighs the additions: another Poseidon2 (+2.47 M), `inst-app` (+1.44 M), open-expression tables (+0.43 M) and others.

**Is it like for like?** The live work grew: rule rows 204,256 → 219,789 and expression rows 142,676 → 151,457. The 0.77× is a power-of-two padding effect on one wide table, and the comparison is padded cells for the same K. It is *not* a proving-time comparison: the unsplit trace exceeds the 79.95 M-cell ceiling and was never proved. Two K proofs took 94.57 s in total. Nor is it evidence that splitting is cheaper in general. §10.23 says "the fall in total padded cells outweighs…" without naming the table (finding F5).

**Cost estimate (arithmetic reproduced).**
- K 1,654 + L 1,654 + binary 1,653 + unary 342 = 5,303.
- (93,550 + 57,225 + 72,599) s = 62.05 h.
- 77.15 h + 8.84 h = 85.99 h.

Per-job means agree with the measured hard runs: K about 56.6 s modelled against 47–49 s measured, L 34.6 s against 31–34 s, Join 36.4 s against 38–40 s.

**Finding F1.** The packing model `1000000 + 160·rows + 256·expressions` (`scripts/judgment-split-demo.py:650`) under-predicts actual padded cells:
- median 1.15×, maximum 1.42× on the 85 measured singleton traces;
- **1.08–1.49×, typically 1.3–1.45×,** on all 17 measured packed prefix batches in `prefix.json`.

The forecast packs ordinary batches with this model, so it packs them too densely. Scaling the model and rerunning the identical forecast:

| Scale | Batches | Proofs | Proof hours | End to end |
|---:|---:|---:|---:|---:|
| 1.00 | 1,538 | 5,303 | 62.0 | 86.0 h |
| 1.15 | 1,631 | 5,580 | 66.2 | 90.6 h |
| 1.30 | 1,837 | 6,202 | 73.8 | 99.1 h |
| 1.45 | 2,080 | 6,926 | 82.4 | 108.7 h |

Calibrated to the packed measurements, the forecast is roughly **6,200–6,900 proofs, 74–82 proof-hours and 99–109 h**. §10.23 (DESIGN.md:7050) says only that "summed singleton costs approximate ordinary packed stores".

## E. Trusted-code diff

`git diff --stat c377fb6 e5f66f1` over `vlean-circuit`, `vlean-link`, `vlean-join`, `vlean-verify`, `vlean-refcheck`, `vlean-hash` and `vlean-cert` gives one change:

- **`crates/vlean-verify/src/export.rs:665–668`** (commit e050809, G3 N2). It is inside `#[cfg(test)] mod comparison`. The test `pinned_init_address_and_info` returns `Ok(())` with a note when `VLEAN_INIT_EXPORT` is unset and the default path is absent.
  - No production effect.
  - Side effect: in any fresh worktree the test now passes vacuously. That was the requested fix. It means "N passed" counts in fresh worktrees include a non-check (note N-a).

No key, pin, rule or hashing change. `docs/reports/g3-keys.json` is unchanged. `count.json` records the SHA-256 `fc60b3dc…a8df`, which the driver checks. The production pin test in the workspace log passed (checked against log only). I did not rerun the pin regeneration.

**Untrusted planner changes.** I reviewed these for whether they could hide a mismatch:
- `vlean-plan` `main.rs` adds `--report` and `manifest-cores`.
- `select.rs` adds a missing-prerequisite report.
- `pipeline.rs` drops the plan and certificate before proving.
- `cut.rs` adds HyperLogLog and exclusive-subtree shortlisting and the new tests.

Selection cannot affect acceptance: native replay, glue, core comparison and the strict verifier decide.

## F. G5 gate commands and mutations (measured)

- `cargo test --release -p vlean-refcheck -p vlean-circuit judgment_boundary`: **73 passed** (refcheck 31, circuit 42, 1 ignored) in 37.6 s.
- G3 forced split, `cargo test --release -p vlean-plan judgment_split_e2e -- --ignored`: **1 passed**, 408.5 s, peak 3.85 GB. It runs idProof at 12 rows from E: interrupted resume, the stale-certificate swap, strict `verify_publication(...).require_unconditional()`, closed-prior verification, the mixed-layout negative ("interface mismatch"), the before-policy negative ("before or after root") and the Link negatives.

**Single deletions** in `crates/vlean-circuit/src/judgment.rs`, each followed by `cargo test -p vlean-circuit judgment_boundary` (debug) and a revert:

| Deletion | Line | Failing tests |
|---|---|---|
| D1: `s.eq(node.kind, c(kind))` in `open_hash` | 18 | **fingerprint only** |
| D2: `s.range(&g, bound)` in `open_hash` | 20 | fingerprint only |
| D3: `provide_once` → `provide` on `JudgmentImport` | 119 | fingerprint, `judgment_boundary_rebuilt_openings` |
| D4: `s.range` on LvlLeq `kl` and `kr` | 83–85 | fingerprint only |
| M1 (repeat of G3): `s.lt(0, rank)` on export | 75 | fingerprint, `judgment_boundary_lvlleq_export_rank_must_be_positive` |

D3 and M1 are pinned behaviourally.

**D2 and D4 appear implied (inference).**
- D2: the consumer's `le(record_bound, consumer_bound)` and the CONST/PROJ `le(owner.rank, bound)` range their differences.
- D4: an imported LvlLeq fact is authenticated by its committed digest, and an export must match a local provider row.

**D1 does not appear implied (inference, no attack trace built).** The open-expression AIR for one constructor reads the store record of `id` and then hashes the node's fields under its own tag. Only this equation forces the stored kind to match the table. Without it a prover could, for example, add a CONST-table row for an FVAR `id` whose fields happen to name a valid slot and level array. The row would provide a second `OpenExprHash(id, bound, digest)` with a constant's digest. A judgment export would then commit to a different term than the one derived. The constraint is present and pinned by the VK fingerprint, so this is a test-coverage gap, not a defect (finding F2).

## G. Claims 6 and 7 (measured)

**§7.3.** Extracting `### 7.3 Rules` to `### 7.4` at both commits gives SHA-256 `d49544407a…fbace` both times. It matches the G3 dispositions.

**Appendix A.** The only row changed in the range is row 98, a Coordinator row. Its status gained ", awaiting owner acknowledgment" (W1). `diff` of all `| User` rows at the two commits is empty. Rows 73, 76 and 78–81 still say "not (individually) reviewed by the user". None is marked resolved.

**G3 findings:**
- **T1:** `five_cut_kinds_from_recorded_theorem` and the strengthened `saved_init_piece_reassembly` are present (`crates/vlean-plan/src/cut.rs`). The first covers each of the five kinds on the committed 3400 theorem recording plus at least 4 pieces at 726 rows. The second asserts at least 145 pieces, at least 11 open cases and at least 12 polymorphic cases. I reran both: `cargo test --release -p vlean-plan --lib corpus`, 2 passed in 30.7 s, peak 0.94 GB.
- **T2:** the code path is in the driver. The useAxiom four-row proof from E is checked against log only (`small.json`). Mixed declaration-and-judgment imports with real K and Link proofs are also present in the Init plans I verified (dispositions list the batches).
- **N1:** the redundancy note is in `g2-boundary-behavior.md`.
- **N2:** see E.
- **N3:** the Assume-mode sentence is in §10.22 (DESIGN.md around line 6585).
- **N4:** `planning-300.json` (checked against log only).
- **W2:** the §7.3 comparison now names `3c49b83`.

## Findings by severity

**Soundness defects:** none found.

**False or overstated claims**

- **F1. The cost forecast is optimistic.** `scripts/judgment-split-demo.py:650` and DESIGN.md:7050–7062. The static packing model under-predicts measured packed padded cells by 8–49% (`prefix.json`, 17 batches).
  - Shown by recomputing the forecast with the model scaled; the table in D gives the commands' results.
  - Change: calibrate `model()` against the prefix batches (or use measured cells), and state the forecast as about 6,200–6,900 proofs and 74–82 proof-hours (about 100–110 h), or give a range.
- **F3. The projection's interval is presented without its prior sensitivity.** DESIGN.md:6932 and 7011–7013. A uniform prior gives 49,488 (45,337–51,881) against Jeffreys 50,789 (46,191–52,241) on identical inputs. Change: report both, or round to "about 50,000 (roughly 45,000–52,000)".

**Weak test**

- **F2. Deleting the open-expression kind equation is caught only by the inventory fingerprint.** `crates/vlean-circuit/src/judgment.rs:18`. Same for the bound and LvlLeq offset ranges at lines 20 and 83–85, which I infer are implied.
  - Command: delete the line, then `cargo test -p vlean-circuit judgment_boundary`. Result: 41 passed, 1 failed (`judgment_boundary_inventory_fingerprint`).
  - Change: add a negative that places a node of another kind in an open-expression table (for example an FVAR id in the CONST table) and requires rejection. Alternatively, record D1/D2/D4 as fingerprint-only, with a redundancy argument for D2/D4, as was done for M5.

**Documentation**

- **F4.** `ROADMAP.md:353` says "95% interval". It should say "conditional predictive interval", conditional on first-pass successes fitting, 240 s recording and 120 s cut search, as §10.23 does.
- **F5.** DESIGN.md:6883 explains the 0.77× only as "the fall in total padded cells". It should name the cause: the 248-wide expression table drops from 2^18 to 2^17 + 2^15 padded rows, saving 24.4 M cells, while live rule and expression rows grow 7.6% and 6.2%. It should also say that the unsplit trace exceeds the ceiling, so no proving-time comparison exists.
- **F6.** The random-sample evidence for the dominant assumption is absent from the documents. The 51,892 first-pass names are treated as certain. Change: record a check like mine (50/50 reproduced rows and roots and fit, slowest 19.6 s) or a larger one, and the q-sensitivity above. The projection falls to 46,820 if 0.5% of first-pass units failed.

**Notes**

- **N-a.** The vlean-verify interface test passes vacuously in fresh worktrees (E).
- **N-b.** `count.json` `classes` labels the three cut deadlines "other failure", while `class_indices` uses "cut search deadline". This is cosmetic.
- **N-c.** The three cut-deadline units were screened at 120 s. Some were probably screened with the pre-shortlist cutter, which landed at 05:48 (`fa982a5`), while the sample started at 05:35. The targets got 360 s and the revised cutter. Only 18394 was re-screened. §10.23 already says longer or cheaper search would settle them.
- **N-d.** `verified-again.json` and `proof-summary.json` group both joint openings under the key "26605", and the first-listed one is 13263's theorem (A).

## Measured versus inferred

**Measured by me:**
- all of A and B;
- the count reproduction and my re-simulations;
- the per-AIR tables;
- the forecast rescaling;
- the 50-unit first-pass recording;
- the release boundary suite and the G3 e2e;
- the five deletions;
- the DESIGN diffs.

**Inferred:** the D1 attack sketch; the redundancy of D2 and D4; the load analysis, which uses the archived load averages.

**From logs only:**
- the 102-unit campaign outcomes (claim 3);
- recorder deadline times;
- native kernel timings;
- proof-stage timings and memory peaks;
- the 526-test workspace (`target/g-run/g4/workspace.log`: 52 result lines, 526 passed / 0 failed / 3 ignored, exit 0, 2,521.16 s, no crate changes after `ec991a6`);
- the useAxiom proof;
- the production pin test.

**Not checked:** re-gluing the executed `plan.json` pieces; proof regeneration; recording any capped or unmeasured unit.
