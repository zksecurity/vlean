# G3 review dispositions

The initial design review examined 8e73376, the committed-code review examined
a580ed5, and the support-removal review examined ece0041. All three were
read-only reviews. The tests and measurements below were run separately.
[Design review](g3-design.md). [Committed-code review](g3-committed-code.md).
[Support-removal review](g3-support-removal.md).

## Cutter and planner design

| Finding | Disposition |
|---|---|
| F1, recorder cap | The executable planner uses a second recording budget for an oversized plain admission. An explicit `--record-rows` also retries coverage records marked resource-limit. Recorder exhaustion remains possible before the cutter receives a certificate. |
| F2, reproducible pieces | Each physical piece has a saved extended certificate in the plan. Its worker checks the consumer export, typed occurrence order, complete public boundaries and row count. The K job authenticates reused proofs against the current VK and commitments. |
| F3, two layouts | The plan records typed physical occurrences and temporary roots. The manifest lists logical declaration batches. Strict publication independently opens every leaf, including every expanded batch. |
| F4, prune placement | Each split replaces precisely one planned B → A insertion. After linking its pieces, Rearrange restores A. Later insertions use their original declaration paths. When either optional table exceeds its padded row budget, staged Rearranges keep the base and rebuild the suffix bottom-up. Every stage is opened against its actual input. The worker checks the item/path cost against Join's proving context and records total cells. |
| F5, packing | Each producer exports a single judgment. The admitting piece exports the declaration. Both occupy their own K batch. Ordinary admissions between splits retain greedy packing. Piece boundaries do not permit inductive admission. |
| F6, reassembly | Glue reads the ordered piece certificates alone. It compares declaration cores and slot interfaces, aligns junction operands structurally and translates IDs and ranks. Replaying the resulting ordinary certificate and comparing its three fields with both the recorded admission and the importer is mandatory at plan time. |
| F7, closure | Only single ordinary admissions enter the cutter. Whole units become available together. Actual replay discovers implicit and proof-only imports. The declaration policy is the only source of assumed entries. |
| F8, costs | Every scored candidate and chosen piece is measured with the production K VK and per-table padding. Shared downward closures and compression tables count. Decision 98 removed all support-specific set rows. |
| F9, observer | The observer only records successful lookups. Store closure separately follows rule fields, arrays, operands and carried types. Glue separately records rank-zero uses and resolves their producer by commitment. An unwind guard clears the thread-local observer. |
| F10, negative tests | Native tests check the policy, whole layout, declared interfaces, shared-address agreement and glue. Link tests use real K public values and check host refusal on wrong and missing paths. Two locally replayable and AIR-valid symmetry pieces cannot schedule from E. The conditional positive control authenticates a closed prior proof with mixed leaves. |

## Committed-code review

| Finding | Disposition |
|---|---|
| 1, nonempty prefix | The PhaseA first-four admission test plans adjacent ordinary and split batches, runs static Link/prune checks, authenticates each job's prefix, and checks layer and middle-root agreement. A separate budget test stages a prune, checks each stage and compares its output to a direct prune. A second production run verified the split between baseP and propAlias from E. It authenticated two retained inputs to the prune and closed all six Links in the new surrounding context. |
| 2, publication negative | The end-to-end negative constructs the actual mixed root and all of its physical batch expansions. Every judgment is labeled with the theorem's display name. The expected error is the declaration interface mismatch. Unit cases also reject unexpanded after subtrees, a batch in the before tree and repeated subtree expansions. |
| 3, Link negatives | Pick an actual judgment occurrence by its stored type. Supply a missing occurrence, a changed sibling, its after-root path and a stale-prefix path to the Link witness builder with the verified K proof. These exercise the host preflight. Existing Link AIR negative tests and production Link proofs exercise the unchanged constraints. |
| 4, piece AIR checks | For the 24 saved Init certificates, one of three budgets uses actual traced costs. The other two exercise the same region builder with a rule-count callback. All three replay, glue and debug every resulting piece. The two measured mid-size Init recordings also have every piece debugged. |
| 5, glue in planning | The planner now glues and replays every selected split and checks the importer again before creating jobs. |
| 6, self-contained specification | DESIGN §§7.8, 8.14, 10.21, 10.22 and 12 describe plan encoding, pruning, publication, costs and the separation between K, recording and Rearrange budgets. |
| 7, prune constants | The stock internal VK gives width 45 for path AIR 43 and 51 for item AIR 44. The runtime compares the planned padded counts to both actual table sizes before proving and emits a structured fit record. |
| 8, inline certificates | Inline certificates keep plan-time inputs durable with a single atomic plan write. Plan size and repeated decoding are scaling limits for G4. The ordinary declaration-only JSON format is unchanged. |
| 9, glue independence | Glue aligns only forced junction equivalences and checks slot interfaces and declared digests. Compatible duplicate IDs may coalesce in a junction. Native replay decides whether the resulting rule sequence is admissible. The checker and the importer establish its output triple. This tests available cuts of a recorded derivation, without proving a representation theorem for arbitrary independently generated pieces. |
| 10, interruption | The split run stops at a completed certificate job, verifies its reuse and replaces a different valid certificate stored under the next job’s key. The existing PhaseA workflow independently verifies cached production proofs and regenerates a withheld inner Join while reusing the remaining jobs. Publication uses a temporary file, flush and atomic rename. |
| 11, observer robustness | Drop resets observation on unwind. Replay uses the calling thread. The cutter reports an error for an unranked use of a cut provider and the planner checks the admitting leaf is present in the mixed tree. |
| 12, retry cause | The second recording is reserved for a row cap or padded-memory refusal. A missing rule, invalid replay or different exporter result keeps its own error. |
| 13, CLI | The native command's strict mode requires an unconditional E-rooted proof and the complete declaration layout. The acceptance record includes the command on the end-to-end artifacts. |

## Review of removing support containment

| Finding | Disposition |
|---|---|
| R1 | The shared conditional fixture now accepts the infer-check consequence of the underivable Check assumption. Rebuilt openings read the shorter digest record. The regenerated inventory fingerprint matches the changed key. |
| R2, R3 | DESIGN §10.21 records the old and regenerated key pairs, widths, security, actual table costs and four local-count measurements. Both declaration controls and the full recursive chain were rerun. |
| R4 | Appendix A row 98 attributes the removal to the coordinator for reporting to the owner. The G2 dispositions distinguish historical retention and the current decision. |
| R5 | Rules §4 distinguishes the structural induction for an assumption-free judgment derivation from the semantic use of valid declaration interfaces. |

The G2 independent review findings, behavioral mutation evidence and the
two-slot exception to W1 are recorded separately. [G2 dispositions](g2-dispositions.md).

## Acceptance environment

The production proof runs use the pinned app(24), leaf and internal presets.
Each proof runs sequentially under systemd with swap disabled. The focused
runner uses 16 Rayon threads in a 30 GiB scope. The workflow also applies
its per-worker memory limit. The isolated release workspace uses eight
Rayon threads, one test thread, two Cargo jobs and a 10 GiB scope. Every
run has a deadline under an hour. Measurements use the fresh workers' scope
peaks or the specified process RSS measurement. They are wall times on this
host.

| Regression | Result |
|---|---|
| Source rules §7.3 compared with aef7c59 and 3c49b83 | Byte-identical, SHA-256 d49544407a501a26f161d30ece00a1f77c07fa937d590b7fad2b1a07643fbace |
| PhaseA strict 65-row unsplit plan from aef7c59 and G3 | Three batches. Identical plan bytes, SHA-256 b9a7c7c0ab57fe14eb0128ec192fb6dabc136ed1c260f3775173d06fcc6999b3 |
| Same unsplit manifest | Identical bytes, SHA-256 de3da7e6f5896f5a07fddd7ada36aa8d555cf4057b7b4086e58970b069cb38f3 |
| Native replay | 1,022 Std, 544 Init and 29 other v3 results byte-identical. All 1,563 historical-format refusals byte-identical. The four SHA-256 values match the G2 disposition table. |
| `cargo test --release -p vlean-circuit judgment_piece_proof -- --ignored --nocapture` | One test passed, four verified K proofs, 90.21 s in the test |
| `cargo test --release -p vlean-join judgment_boundary_production_key_pins` | One passed, zero failed, 5.67 s in the pin test |
| Revised production fit | Both original declaration-only K controls verified. The unit 25900 proof verified through L, J0 and J. See DESIGN §10.21 for cells, security, seconds and peak bytes. |

A preliminary comparison built a historical source snapshot in the shared
Cargo target. Some shared path-package products then referred to that snapshot.
The current production crates were rebuilt from this checkout, and the
unsplit plan and manifest were generated and compared again. Preliminary
test results using those stale products are excluded. The independent
single-source-deletion tests were run in scratch copies. Their changed keys
are absent from the production checkout.

All three Opus reports are preserved unedited. The remaining owner items are
confirmation of the 224-AIR implementation target and acknowledgment of
decision 98. The single-store question for arbitrary independently generated
pieces under different universe spellings remains separate from these cuts
of one recording. The baseline and sampled work cannot establish an updated
strict Init count.


## Production results

`cargo test --release -p vlean-plan judgment_split_e2e -- --ignored --nocapture`
ran in the focused scope. Its output ended with

```text
split 4 K proofs, 4 recursive nodes, final root [361019930, 894047988, 31336967, 1605352820, 1117356637, 835892160, 1392375251, 1314140583], verified from E
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out; finished in 265.33s
elapsed=525.26 peak_kib=4185212
```

The outer elapsed time includes waiting for the release build and the
compilation. `phase-a-workflow-852201-0/jobs.log` records four K, four L,
three Replace and one Rearrange. The latter kept one item with three path
rows, 231 item/path cells and 15,030,911 total padded main cells. The largest
worker scope reached 4,283,252,736 bytes. Both verifier CLIs returned exit
zero, unconditional from E, with no axioms. The strict command took 6.00 s
including key loading. The neighboring-batch run in `adjacent-jobs.log`
produced and strictly verified the separate three-declaration root in
DESIGN §10.22. Reproduction for the single-declaration example uses

```sh
vlean-plan plan tests/lean/PhaseA.ndjson RUN --coverage crates/vlean-plan/tests/data/phase-a.ndjson --strict --rows 12 --name idProof
vlean-plan run tests/lean/PhaseA.ndjson RUN
vlean-plan opening RUN/manifest.json 0 0 >OPENING.json
vlean-verify --strict-publication RUN/manifest.json tests/lean/PhaseA.ndjson POLICY.json OPENING.json RUN/final.proof
```

The policy specifies the published root, theorem `[{"str":"idProof"}]`
and empty `allowed_axioms` and `before` arrays. For the neighboring run
select `--name baseP --name idProof --name propAlias` and open batch 1,
entry 0. Every saved measurement in DESIGN §10.22 passed piece replay,
glue-back replay and the AIR debugger. The two largest measured cuts
(at their respective row and memory budgets) each have a real K proof.
Neither mid-sized Init recording has a Link or Join proof in this sample.

## Focused regression tails

The native package command `cargo test -p vlean-hash -p vlean-cert -p
vlean-refcheck` passed 98 tests, with zero failures and zero ignored.
The final nonempty integration target reported

```text
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.07s
```

`cargo test -p vlean-circuit judgment_boundary` reported

```text
test result: ok. 42 passed; 0 failed; 1 ignored; 0 measured; 133 filtered out; finished in 53.53s
```

The ignored four-proof production test passed separately. The optional
concrete-trace audit of the same 42 tests passed in 165.44 s. All 733
nonconstant equations and all 992 interactions in the boundary inventory
have a named rejected trace and a measured residual. The remaining imports
equation is the constant zero. This evidence is separate from acceptance
under an isolated source deletion. [Behavioral table](g2-boundary-behavior.md).

The standalone corpus comparison reads each baseline's exact pathname list,
replays in that order, checks exit status and compares stdout and stderr
bytes. The results and their full-output SHA-256 values are in
`target/g-run/g3/native-identical.log`. The regenerated production key record
has SHA-256 fc60b3dc78bb52e2fa462002f9fa007c552dc4dbe05470c1fe0781637c8ea8df.
`cargo fmt --all -- --check` and `git diff --check` passed.

No scratch files were deleted. For eventual space reclamation,
`target/g-run/g3/scratch-build-artifacts/` holds about 18 GiB of superseded
Cargo path-package products from the historical comparison. The disposable
source snapshots are `target/g-run/g3/g2-plan-source/` and
`target/g-run/g3/mutation-source/`. The other acceptance logs and proof run
directories contain the observations cited above.

The final `cargo test -p vlean-plan -p vlean-verify` run passed 30 tests.
The separately run production split test is its only ignored test. The
nonempty target and outer timer lines were

```text
test result: ok. 22 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 103.61s
test result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 296.82s
test result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 48.53s
elapsed=451.09 peak_kib=4189464
```

## Isolated release regression

All 52 targets finished. **525 passed, zero failed and 3 were
ignored.** The ignored production split, four-piece K proof and external-input
Link measurements passed separately. The regression used the release
workspace command below with no simultaneous builds or proof runs. The
source and tests are at b9754d6. Later commits update documents.

```sh
/usr/bin/time -o target/g-run/g3/workspace.time -f 'elapsed_seconds=%e peak_kib=%M exit=%x' \
  timeout --kill-after=10s 55m systemd-run --scope -q \
  -p MemoryMax=10G -p MemorySwapMax=0 \
  env CARGO_TARGET_DIR=/root/vlean/target CARGO_BUILD_JOBS=2 \
  RAYON_NUM_THREADS=8 RUST_TEST_THREADS=1 cargo test --release --workspace \
  >target/g-run/g3/workspace.log 2>&1
```

```text
   Doc-tests vlean_verify

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

elapsed_seconds=2406.80 peak_kib=4194496 exit=0
```


## Independent verification at c377fb6

The [independent report](g3-independent-verification.md) accepts G3 with
required coverage changes. N1 is recorded in the boundary behaviour table.
N2 skips the external Init comparison in a fresh worktree when its default
input is absent. An explicit `VLEAN_INIT_EXPORT` still has to exist and
match the pinned SHA-256. N3 is documented in §10.22. W1 clarifies the
status column of row 98. W2 adds the gate commit to the §7.3 comparison.

T1 adds the 2,902-row theorem recording `ByteArray.extract_same` to the
committed corpus. From its observed provider graph the new test cuts a
consumed provider of each of Check, Infer, Red, DefEq and LvlLeq. Each pair
passes the debugger and its glued replay reproduces the original core. The
same theorem at 726 rows must need at least four pieces. Across the older
72 cases the regression now requires at least 145 pieces, eleven cases with
open boundaries and twelve with universe parameters. Both focused tests pass.

N4 measured an executable strict plan for 300 Init units under the new K
budget, including the real singleton and packed trace checks. It took 35.11 s,
peaked at 1,384,144 KiB RSS, and returned one batch covering 419 declarations.
[Inputs and output](../judgment-split/planning-300.json).

T2 now runs the PhaseA theorem useAxiom from E together with its two
axioms. At four rows per K, physical batches 2 and 4 import declarations
and judgments. Five K and five Link jobs, including checked K reuse,
feed two Rearranges and the other Joins. The strict native verifier
authenticated the theorem with the explicit bound {baseP, baseProof}.
[Worker and verifier records](../judgment-split/small.json).

The three focused Init recordings also exercised mixed declaration and
judgment imports with real K and Link proofs. The injEq plan uses both
kinds in physical batch 2. In the shared plan they occur in batches 8
and 9 of unit 13263 and batches 12, 14 and 16 of unit 26605.
