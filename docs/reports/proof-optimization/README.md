# Proving performance

Run these commands from the repository root. The measurements use the pinned release toolchain, debug information disabled, 16 Rayon threads and an AMD EPYC Rome with AVX2 on Linux. GNU time records elapsed seconds, maximum RSS in KiB, user seconds and system seconds. The final native and portable measurements are in the [end-to-end comparison](#end-to-end-comparison). The pipeline total is the sum of plan, scheduler and independent verification wall times. Runs use fresh directories. K and the scheduler workers run in systemd scopes with cgroup v2 memory accounting.

```bash
s=docs/reports/proof-optimization
export CARGO_TARGET_DIR="$PWD/target/bench-build-generic"
export VLEAN_BIN="$CARGO_TARGET_DIR/release"
# Set an empty flag list for the generic build.
RUSTFLAGS='' bash "$s/build.sh"
mkdir -p target/bench
# Reproduce the original plain-allocator baseline on its source revision.
export GLIBC_TUNABLES=''
for i in 1 2; do
    bash "$s/unit.sh" "target/bench/generic-unit-$i"
    bash "$s/phase.sh" "target/bench/generic-phase-$i"
done
```

Set `VLEAN_INPUTS` to the directory containing the pinned `c3-native-init.ndjson` export and `g7/closing/3679.bin` to override the default `/root/vlean/target`. Recording checks the certificate against the retained SHA-256. For just the proof run with the historical small-unit setting, set `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` and use `bash "$s/prove.sh" target/bench/proof-1`. The PhaseA benchmark checks a fixed expected root, theorem and axiom policy with a separately invoked verifier. Set `VLEAN_ROWS=48` for the four-batch fixture. Set `VLEAN_BIN` to select another build's release directory.

| Source/configuration | Unit 3679 wall (s) | Peak RSS (KiB) | Record (s) | PhaseA two batches (s) |
|---|---:|---:|---:|---:|
| Earlier engineer’s measurement (see below), 79c9f3f | 28.44, 28.50 | 3,687,192–3,689,204 | 15.66 | 118.13 |
| 0. Fresh generic, 79c9f3f | 27.39, 27.34 | 3,687,800, 3,687,736 | 15.38, 15.56 | 122.00, 113.95 |
| Final 1ba1153, generic + glibc hint | 20.63, 20.72, 21.06 | 2,304,192, 2,303,368, 2,304,048 | 12.93, 13.34, 13.07 | 96.25, 95.34, 93.63 |
| Final 1ba1153, native + glibc hint | 7.77, 7.69, 8.07 | 2,306,232, 2,302,560, 2,303,252 | 10.88, 11.22, 11.40 | 37.63, 37.51, 36.82 |
| 159c27e, native scheduler policy (kernel worker) | 7.70, 8.39 | 2,302,236, 2,304,008 | — | 37.07, 39.53 |

The 1ba1153 rows measure the historical uniform hint. The 159c27e row times the production kernel worker and fresh PhaseA publications under the per-job policy. [Scheduler validation](#verification-through-the-scheduler)

Use `python3 "$s/results.py" target/bench/generic-{unit,phase}-{1,2}` to summarize the runs. Machine RSS and systemd scope peaks use different accounting. The pipeline's `run.log` records each worker's cgroup peak in bytes.

The first row transcribes the earlier measurement report, *Proving cost on PhaseA and one real Init theorem*. Its instrumented K outputs are in the retained `target/measure/init/` and its production scheduler output is in `target/measure/production/`. Its four-batch run verified the second fixed root in `phase.sh` (`target/measure/four/verify.log`). The fresh runs use uninstrumented binaries from a separate Cargo target directory. Local output names were `target/step1/base-{unit,phase}-{1,2}`.

## Build comparisons

Each profile uses the same commands as the generic baseline. Unset `RUSTFLAGS` for the repository default. For each candidate, use a fresh build directory, set `VLEAN_BIN="$CARGO_TARGET_DIR/release"`, build once and run the following pair twice. Here `tag` identifies the configuration.

```bash
for i in 1 2; do
    bash "$s/prove.sh" "target/bench/$tag-unit-$i"
    bash "$s/phase.sh" "target/bench/$tag-phase-$i"
done
```

Use `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1`, `CARGO_PROFILE_RELEASE_LTO=thin`, or both for the compiler experiments. For allocator trials pass `--features openvm-stark-backend/mimalloc` or `--features openvm-stark-backend/jemalloc` to the build. For the glibc transparent huge page trial use the native binary and set `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` in the benchmark environment. The host's transparent huge page setting was `madvise`.

For cross-verification, run the generic verifier against each native fresh publication and the native verifier against each generic publication. With `bin` the independent verifier's release directory and `run` the other build's output directory:

```bash
"$bin/vlean-verify" --require-unconditional tests/lean/PhaseA.ndjson \
    "$run/policy.json" "$run/opening.json" "$run/final.proof" | cmp - "$run/verify.log"
```

Both directions matched on both repetitions. `cargo test --release -p vlean-join judgment_boundary_production_key_pins` passed. The serialized keys generated with the existing `docs/reports/init-row-census/g7/key-bytes.rs` example matched all eight SHA-256 values and lengths in `docs/reports/judgment-split/g8/keys.json`.

| Native configuration | Unit seconds | Unit peak KiB | Pipeline seconds | Pipeline peak KiB | Decision |
|---|---:|---:|---:|---:|---|
| native | 13.67, 13.74 | 3687856 | 51.68, 54.23 | 4198156 | Adopt host CPU target |
| glibc THP | 17.57, 12.47, 11.09 | 3696644 | 45.56, 45.29 | 4201748 | Noisy unit result, revisited below |
| Thin LTO | 13.38, 14.04 | 3686276 | 54.08, 52.87 | 4226660 | Unit mean missed 3% |
| One codegen unit | 13.99, 13.91 | 3691856 | 53.70, 54.06 | 4210456 | Unit mean missed 3% |
| Thin LTO + one codegen unit | 14.06, 14.57 | 3689248 | 55.48, 55.12 | 4231484 | Unit mean missed 3% |
| mimalloc | 12.08, 11.48 | 3994652 | 44.70, 44.30 | 4132568 | Unit peak exceeded +5% |
| jemalloc | 14.70, 14.24 | 3688528 | 54.20, 53.94 | 3897896 | Unit mean missed 3% |

Each optional setting was compared against the native build using mean wall time and the highest observed RSS on each workload. A third THP K run followed the 5.10 s spread in the initial pair. Its three-run mean was 13.71 s versus 13.71 s native, despite a 14% pipeline speedup. Mimalloc improved mean K and pipeline time by 14% and 16% respectively. Jemalloc reduced peak pipeline RSS by 7.1%. The host-specific setting produced the measured speedup with the existing release profile and allocator. Fixed AVX2 would define a different CPU deployment floor.

## Producer key reuse

A fresh J0 worker can reuse the two link proofs from a completed 80-row PhaseA run. To reproduce the comparison use the same input plan and links on both revisions, a fresh directory for each worker, and 16 threads.

```bash
mkdir "$out"
cp "$source_run/plan.json" "$out/"
cp -r "$source_run/links" "$out/"
RAYON_NUM_THREADS=16 systemd-run --scope -q -p MemoryMax=10240M -p MemorySwapMax=0 \
    /usr/bin/time -f '%e %M' timeout 590 "$VLEAN_BIN/vlean-plan" worker \
    tests/lean/PhaseA.ndjson "$out" join 2
```

| Item 2 workload | Before (s) | After (s) | Before / after highest RSS (KiB) |
|---|---:|---:|---:|
| Fresh J0 with the same child files | 13.54, 12.63 | 11.23, 10.47 | 4,197,696 / 4,206,776 |
| PhaseA including independent verification | 51.68, 54.23 | 50.29, 51.30 | 4,198,156 / 4,210,536 |

The J0 worker borrows its locally generated child key for decoding. A join keyed by the validated child flag retains the pin derived from its local commitment for its own post-proof check. A link worker already builds K and L once per process. Final publication and the independent verifier start with fresh locally generated keys.

The PhaseA before values are from `target/step1/native-phase-{1,2}`.

## Witness identity

Item 3 was deferred. Two unmodified processes at 79c9f3f with identical inputs,
16 threads and identical binaries produced different cell digests on every requested workload.
The old std HashMap randomizes iteration in `messages_on_bus`. The abstraction-scope,
axiom-union and axiom-subset builders append rows in the supplied order. A repeatable
order for these requests would establish a new trace baseline. Trace construction on
the generic 3679 runs took 2.898 and 2.857 s (`trace_seconds` in the two `unit.sh` proof JSON files).

| Certificate | First SHA-256 | Second SHA-256 |
|---|---|---|
| 3679 | `f20afc12f03f9a5fde8213d626b5d641cd751a5cdd7a9cea0172bd9c76fd93d4` | `4b203b36551069af12fdb80cb4009f913103a81b2528593e2dfe56717ca2cfee` |
| 3949 | `106b15ac9f751c4c34db83c4dad12d0fd56395022edbbe002fbffbe505e0a5ef` | `603639276c15faff538e1bf29fcd165fb1d1bc2c58aacb79b084b5db7f6819c7` |
| PhaseA 41e1… | `aff2120694e509987103f848b4d21209717493cb5ed3cd26f6e8ce9d5d82981c` | `32b075b2e33242dd5526413f3d5482a7ecce8b27eddaa1757db79ee4a36c73ed` |
| PhaseA 7022… | `63fd5643b563837730a3f95ac585d6d53cbf10866235ebfe1b9a6f34e1f23c0d` | `3f9e783aae09f2f822774f0b1ad271e7fb4846d8afe2aa0845e2706169cfccc9` |

The comparison streams the AIR presence, dimensions, every canonical little-endian cell
and all trace public values in registration order. For a clean baseline checkout, use the
following commands. Use `/root/vlean/target/g7/closing/{3679,3949}.bin` and both
`target/bench/generic-phase-1/certificates/*.bin` files produced by the baseline commands.
Set `cert` to one input path at a time and compare the digest files with `cmp`.
Unit 3949 fit the 10 GiB scope for trace generation.

```bash
set -euo pipefail
out="$PWD/target/trace-baseline"
mkdir -p "$out/src"
git archive 79c9f3f | tar -xf - -C "$out/src"
git show 398f744:docs/reports/proof-optimization/trace_bytes.rs >"$out/src/crates/vlean-plan/examples/trace_bytes.rs"
RUSTFLAGS='' CARGO_TARGET_DIR="$out/build" CARGO_PROFILE_RELEASE_DEBUG=0 cargo build \
    --manifest-path "$out/src/Cargo.toml" --locked --release -p vlean-plan --example trace_bytes
for i in 1 2; do
    RAYON_NUM_THREADS=16 systemd-run --scope -q -p MemoryMax=10240M -p MemorySwapMax=0 \
        timeout 590 "$out/build/release/examples/trace_bytes" "$cert" | sha256sum >"$out/$i.sha"
done
cmp "$out/1.sha" "$out/2.sha"
```

## Moving K traces and certificates

| Item 4, unit 3679 | Wall seconds | Peak RSS KiB |
|---|---:|---:|
| Borrowed inputs | 13.67, 13.74 | 3,686,820, 3,687,856 |
| Owned inputs | 14.32, 14.03 | 3,639,376, 3,639,408 |

The `prove.sh` harness and the production kernel worker now both move the certificate into normalization and the trace matrices and public values into OpenVM's proving context. Both proofs verified with 30,210,046 padded cells and the original replayed public commitments. Peak RSS fell by 47.3 MiB comparing the high-water marks. The measured wall times rose.

## Certificate loading

| Item 5 workload, native build | Before | After |
|---|---:|---:|
| Record 3679, wall s | 14.06, 13.47 | 11.87, 11.68 |
| Record 3679, peak KiB | 702,948, 703,012 | 720,856, 720,768 |
| PhaseA certificate workers, sum of reported s | .00804, .00685 | .00497, .00372 |
| PhaseA through independent verification, s | 50.29, 51.30 (item 2) | 52.96, 52.35 (items 4 and 5) |

The timing command for recording alone is the `vlean-certify` invocation in `unit.sh`.
Each native recorder read the same export. Both new certificates matched the retained 3679 file
byte for byte. Both sets of PhaseA files matched the generic baseline with
`diff -qr "$before/certificates" "$after/certificates"`. The two SHA-256 values were
`bbd4d8774fb7ebd90bad76097df16c482decf0956dfe846093493f37088614f5` and
`ef0c02ece2ffdd9ba1c39a9c702e6ff4beea7a71af2c8784abc1adb4f0909e23`.

The recorder and planner feed one decoded line to both the importer and the kernel environment.
For ordinary multi-batch plans a single bounded worker reuses the source and publishes each
certificate atomically. Its first batch time includes loading the source. Its per-batch cgroup
peaks are cumulative within that scope. On any shared failure the scheduler retries each batch
in a fresh process. Each retry reloads the export and validates its source and any published
certificate. A failing isolated worker reports the batch and its recovery command.

The bounded planner worker has a larger memory trade-off than the standalone recorder.
On the full pinned export with an existing G8 extension certificate, validation took
13.54/13.35 s before and 11.43/11.31 s after. RSS was 497,676/497,656 KiB before and
745,892/745,868 KiB after. Peak cgroup usage increased from 506,085,376 to
760,582,144 bytes. Previously the planner freed the full importer before building the
recording environment. A one-pass loader keeps both live while reading. All four workers
reported `created=false`. Reproduce with a fresh output directory for each repetition
and the corresponding before/after planner binary.

```bash
src=/root/vlean/target/g8/4411-closure/extension
mkdir "$out"
cp "$src/plan.json" "$out/"
cp -r "$src/certificates" "$out/"
RAYON_NUM_THREADS=16 systemd-run --scope -q -p MemoryMax=10240M -p MemorySwapMax=0 \
    /usr/bin/time -f '%e %M' timeout 590 "$bin/vlean-plan" worker \
    /root/vlean/target/c3-native-init.ndjson "$out" certificate 0
```

## Regression checks

All test commands used the pinned lockfile, the native release build, `CARGO_PROFILE_RELEASE_DEBUG=0`, `RAYON_NUM_THREADS=16` and `RUST_TEST_THREADS=2`. The worktree's `target/c3-native-init.ndjson` was a symlink to the read-only pinned export. The workspace suite ran alone.

| Command after change | Passed | Failed | Ignored |
|---|---:|---:|---:|
| Item 2, `cargo test --locked --release -p vlean-join -p vlean-plan` | 46 | 0 | 1 |
| Item 4, `cargo test --locked --release -p vlean-circuit -p vlean-spike -p vlean-plan` | 206 | 0 | 3 |
| Item 5, `cargo test --locked --release -p vlean-trace -p vlean-import -p vlean-plan` | 145 | 0 | 1 |
| Workspace suite for this step, `cargo test --locked --release --workspace` | 500 | 0 | 7 |

The workspace run took 829.55 s. All enabled tests ran. The seven explicitly ignored cases cover the two G7 Init census checks, the Init export address comparison, the external real-fit link measurement, two production judgment-proof exercises and the large rank-wraparound cycle.

The optional scheduler experiment was conditional on completing the witness work. Its native four-batch gain was not evaluated in this pass.

## Change and review index

The table identifies the changed components and the review disposition.

| Item | Other changed files | Pair review and disposition |
|---|---|---|
| 0. Baseline | Report scripts `build.sh`, `unit.sh`, `prove.sh`, `phase.sh`, `results.py` | Verified fresh results. Added attribution to the earlier report, distinguished the four-batch fixture from fresh runs, and clarified paths, RSS and scope accounting. |
| 1. Build | `.cargo/config.toml` | Considered explicit AVX2. Retained the measured host-native default for local builds; an empty `RUSTFLAGS`, as in the generic build above, gives a portable binary. Repeated the noisy THP unit trial and reported the allocator trade-offs against native. |
| 2. Keys | `crates/vlean-join/src/{lib,trace}.rs`, `crates/vlean-plan/src/pipeline.rs` | Confirmed flag guards, deterministic locally derived pins, race safety and independent key generation on final publication and consumption. Identified the PhaseA before directories in the report. |
| 3. Trace identity | Report tool `trace_bytes.rs` | Confirmed the baseline row-order issue and the deferral. Added exact certificate locations and the source of the witness timings. |
| 4. Ownership | `crates/vlean-circuit/src/{lib,witness}.rs`, `crates/vlean-spike/src/kernel/circuit.rs`, `crates/vlean-plan/src/pipeline.rs`, `crates/vlean-plan/examples/census_prove.rs` | Confirmed the moves, borrowed public APIs and validation. Restored the private borrowed test helper after five test callers failed to compile. The three affected suites passed on retry. |
| 5. Certificates | `crates/vlean-import/src/lib.rs`, `crates/vlean-trace/src/{env.rs,bin/vlean-certify.rs}`, `crates/vlean-plan/src/{pipeline,select}.rs` | Confirmed the byte comparisons, source reuse and atomic resume. Measured the full-export planner worker separately after review identified the longer overlap of live allocations. |
| 6. Scheduling | None | Design consultation recommended admission by summed hard scope limits, a shared thread budget and draining in-flight jobs under the run lock. Deferred with item 3 outstanding. |

## Phase D kernel circuit

The same host ran native release builds of 398f744 and ecd4b02. Each timing used a fresh output directory, 16 Rayon threads and the harness commands above. The Init unit time starts with the retained certificate and ends after K verification and comparison of both public commitments with replay. PhaseA time sums planning, running and independent verification. Peak RSS is the maximum per-command process high-water mark, in KiB.

| Verified workload | Before wall s | Phase D wall s | Before peak KiB | Phase D peak KiB |
|---|---:|---:|---:|---:|
| Init 3679, 76,950 rules | 14.05, 13.87 | 11.65, 11.32 | 3,639,800, 3,639,624 | 2,285,044, 2,284,532 |
| PhaseA, two batches | 54.42, 54.20 | 45.48, 44.57 | 4,159,436, 4,157,480 | 4,185,896, 4,219,988 |

Mean wall time fell 17.7% for 3679 and 17.1% for PhaseA. The largest 3679 RSS fell 37.2%. The largest PhaseA RSS rose 1.5%. The four independent PhaseA verifier outputs were identical, including the root, theorem address, info and allowed axiom set. Each accepted an unconditional publication of `useAxiom`. In these runs, before canonical lookup ordering, dependent tables could vary in row order. Equivalence here uses replayed public values and verification.

| Registered K inventory | AIRs | Columns | Interaction slots | Scalar constraints | expression-2 columns / slots |
|---|---:|---:|---:|---:|---:|
| 398f744 | 224 | 27,643 | 12,410 | 10,556 | 248 / 116 |
| Bounded maximum, 3a52dd9 | 224 | 27,559 | 12,239 | 10,309 | 221 / 89 |
| Range12, a2bcb3e | 225 | 27,561 | 10,384 | 10,312 | 221 / 65 |
| Rule record reuse, 9cb0c6b | 225 | 22,560 | 9,232 | 10,299 | 221 / 65 |
| Shared binary expression checks, ecd4b02 | 225 | 22,495 | 9,206 | 10,268 | 156 / 39 |

For record reuse alone, `inst-app` goes from 88/15 columns/slots to 66/12, `red-app` from 87/17 to 55/13 and `red-beta` from 119/20 to 75/14. Range12 had already reduced the baseline slot counts on those three AIRs from 16, 20 and 22 to 15, 17 and 20.

| Unit 3679 | Before | Phase D |
|---|---:|---:|
| Active AIRs | 98 | 99 |
| Padded main cells | 30,210,046 | 21,585,428 |
| Interaction slots × trace height | 9,909,538 | 4,176,110 |
| Lifted interaction slots | 9,915,280 | 4,180,608 |
| expression-2 padded height | 65,536 | 65,536 |
| expression-2 cells | 16,252,928 | 10,223,616 |
| expression-2 lifted interaction slots | 7,602,176 | 2,555,904 |

The census used `vlean-plan --example census_cost` on the retained certificate. Lifted slots sum `slots × max(height, 16)` over active AIRs. The per-AIR table aligns the keys by AIR name, includes inactive AIRs at height zero and counts both range tables. Its column sums agree with the two independent census runs. [Per-AIR costs for 3679](3679-air-costs.tsv).

The new production key also verified Init 3949 against both replayed commitments within the 10,240 MiB scope. Its 543,260 rules occupied 88,126,700 padded cells. Wall time was 28.97 s and peak RSS was 8,025,232 KiB. The link's K constraint table takes 126,993 rows, padded to 131,072. Baseline G3 took 153,918 rows, padded to 262,144. G2 used 154,048 before the G3 judgment changes. DESIGN §10.17 summarizes the registered budgets. The key records contain the four pin pairs, the inventories, the security calculations and the serialized sizes and hashes. [Production key report](kernel-keys.json), [before and after key files](kernel-key-files.json).

The planner still budgets 112 bytes per padded cell plus a fixed 1,700 MiB reserve. On the earlier circuit, unsplit unit 3949 had 130,460,776 padded cells and peaked at 14,206.5 MiB against a 15,634.7 MiB estimate. The direct proof above fits the 10 GiB limit while its cell count is above the planner's cutoff of 79,953,920. A refit needs measurements across different table mixes. [Earlier calibration](../init-row-census/report.md#g7-unsplit-k-calibration).

### Reviews and equivalence checks

The two pre-implementation reviews cover the equations and the specification. The integer-maximum proof distinguishes field equality on either branch from the bounded-integer interpretation. The product-step sites retain the previous gadget because the operand `nu + 1` may reach 2²⁸. Even at that boundary the two encodings check the same field residue on each selected branch. Changing both sites would save four columns and three interactions per call. Simplification's comparison keys have direct bounds from their rule schema. [Proposal review](../reviews/phase-d-gadget-proposals.md), [specification review](../reviews/phase-d-gadget-specification.md).

| Change | Circuit tests passed / ignored | Pair findings and disposition |
|---|---:|---|
| Bounded maximum | 169 / 1 | Wrong choice with adjusted output and split, non-boolean choice, wrong product and field mutations rejected. Strict ties select the left payload. Added adjacent-key, inactive-row and unselected-payload checks. Group construction and silent padding pass. [Review](../reviews/phase-d-bounded-maximum.md). |
| Range12 | 171 / 1 | Consistent splits with high limb 4,096 or 65,535, an oversized low limb, and individual provider value/count changes rejected. Updated range-specific diagnostics and the group oracle. The review identified a planner statistic that assumed Poseidon2 occupied index 1. Its padding count now uses the Spec table interval. [Review](../reviews/phase-d-range12.md). |
| Record reuse | 173 / 1 | Tested distinct widths, buses, gates and normalized IDs, including cell tags and offsets. Mutating fields of each of red-beta's six Expr and two ExprArray records unbalanced the bus. The structural gate test exercises a distinction the fixed-row quotient/string oracle cannot make. Registered counts were checked by keygen. [Review](../reviews/phase-d-store-records.md). |
| Shared expression rows | 174 / 1 | For APP, LAM and PI the suite mutates both child IDs, each constrained shared cell, maxima, axiom-union fields and selector combinations. Rebuilding the child split for a self-reference still fails Range12. The review prompted tests on both a closed and an open body for each of LAM and PI, using the `stringIota` and `stringRightAlias` fixture. The test pins the registered 156/39/79 inventory. [Review](../reviews/phase-d-binary-expressions.md). |

The enabled inductive, nested, judgment-boundary, literal, quotient, string and arithmetic negative suites ran with each change. Rejections cover replay, intake, local equations and bus balance according to the existing oracle for each case. The native K test compares the export root with the importer and the import chain with replay on its batch corpus, including constructor-free and direct inductives. An additional app(24) proof of `eliminateEmpty` verified with 168,508 cells. Four production judgment-entry K proofs (producer, consumer, mixed and open) verified both commitments against replay.

The production split workflow also verified four K proofs and four recursive nodes from the empty before-root. The six pair reports are retained verbatim. Review follow-ups are 6a7f043 (bounded maxima), ed75903 (Range12), 2dd6d74 (record reuse) and 1d2275c (binary expressions). At this stage, Appendix A rows 104 and 105 used the coordinator attribution. They now use the decision log’s existing Draft label, with the scope of owner approval recorded in row 105.

The existing `vlean-circuit --example replay` AIR debugger evaluated every local equation and checked the bus multisets of both revisions on the same nine certificates. The import-chain and export-root field limbs matched on all nine. The sample includes both Init files, the inductive control, both ordinary PhaseA batches and all four certificates from the judgment-split workflow. [Verified public commitments](kernel-public-values.tsv).

### Phase D release suite and retained files

The isolated `cargo test --locked --release --workspace` run completed in 687.90 s. Across 53 test targets, **506 passed, 0 failed, 7 were ignored**. The production judgment-piece and split-workflow tests also passed in their separate runs above. The other five ignored cases are the two G7 census tests, the pinned Init address comparison, the external-input link measurement and the spike's large rank-cycle exercise.

An earlier workspace attempt stopped at the historical stock link AIR 19 inventory assertion (actual 57/78/101, expected 57/78/100). Range12 is a required K AIR, so the recursive ProofShapeAir adds one child-presence equation. The generated L inventory and layer pins already included it. Commit 6b125ee updates the test and its documented total. The focused inventory test passed before the full rerun.

The worktree's `target/` occupied 5.0 GiB after the run. Disposable Phase D artifacts are `target/phase-d-*`, including the archived baseline, its build, timing directories, serialized keys and test logs, plus `target/g-run/g3/phase-a-workflow-3511960-0` from the separate split-workflow proof. The committed reports contain the measurements, pins, reviews and public commitments.

### Rule fusion estimates

On unit 3679, 69,887 of 95,717 successful premise edges had a single-use provider.
The following estimates use the circuit before the re-encodings. None of the three fusions is implemented.

- Inlining `inst-skip` into `inst-app` covers 11,633 of 76,950 rule rows. With 12–16 extra columns and four slots per padded application row, the tables pad to 8,192 and 16,384 rows. Estimated savings are 647,168–712,704 cells (2.14–2.36%) and 204,800 lifted slots (2.07%).
- Fusing `red-app` with the first premise of `red-trans` covers 4,733 disjoint pairs. At 143 columns and 38 slots over 8,192 padded rows, estimated savings are 241,664 cells (0.80%) and 57,344 lifted slots (0.58%).
- Moving a fresh expression's store row into its producing `inst` row has a coordinator estimate of up to 7% of interactions. The edge study does not derive a layout or quantify the cost of preserving store-ID uniqueness.

## Worker allocation policy

Three interleaved native repetitions per configuration at 6f0a761 used glibc 2.43
and host THP mode `madvise`. Each pair ran `prove.sh` and `phase.sh` first with
the variable unset, then with `GLIBC_TUNABLES=glibc.malloc.hugetlb=1`. With the current harness, use `GLIBC_TUNABLES=''` to reproduce the plain configuration for both commands.

| Workload | Plain wall s | THP wall s | Largest RSS KiB, plain / THP | Mean wall reduction |
|---|---|---|---:|---:|
| 3679 | 11.17, 11.11, 11.27 | 9.13, 9.11, 8.75 | 2,284,956 / 2,323,212 | 19.6% |
| PhaseA | 44.97, 45.09, 45.46 | 36.62, 37.26, 38.85 | 4,220,204 / 4,186,824 | 16.8% |

The original planner default set `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` on every worker when the caller left the variable unset. On Linux with supporting glibc and
transparent huge pages enabled for advised mappings, this asks malloc to use
`MADV_HUGEPAGE` for eligible allocations. Set `GLIBC_TUNABLES=''` to turn the
default off. An existing setting is passed through. Proof verification is independent
of this allocation hint.



### Unit 3949 in a 10 GiB scope

The preliminary workspace test build was stopped before the first run. No other
build or proof ran concurrently. Six native runs used the same retained certificate and binary, 16 Rayon threads
and a fresh 10,240 MiB, zero-swap scope per proof. Each pair ran with `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` first and with `GLIBC_TUNABLES=''` second. Run
`bash docs/reports/proof-optimization/prove.sh "$out" /root/vlean/target/g7/closing/3949.bin`
with a fresh output directory and the corresponding environment for each trial.
All six proofs verified against replay.

| Pair | Huge-page hint | Wall s | Trace s | Peak RSS KiB |
|---:|---|---:|---:|---:|
| 1 | Default | 26.26 | 3.727 | 7,968,512 |
| 1 | Off | 20.21 | 4.152 | 7,947,840 |
| 2 | Default | 25.37 | 3.753 | 7,956,136 |
| 2 | Off | 21.07 | 4.244 | 7,970,616 |
| 3 | Default | 24.97 | 3.655 | 7,963,444 |
| 3 | Off | 20.34 | 4.089 | 7,972,084 |

The hint reduced mean trace generation from 4.162 to 3.712 seconds but increased
mean wall time from 20.54 to 25.53 seconds (24.3%). Peak RSS stayed within
0.4% across all six runs, at about 76% of the scope limit. The proving call
alone averaged 20.12 seconds with the hint and 14.25 seconds without it. System
CPU time ranged from 14.63 to 15.46 seconds with the hint and 8.60 to 9.32
seconds without it. The experiment does not isolate the cause. The smaller workloads above benefit from the
hint. This comparison motivated the intermediate-size measurements below.

### Worker defaults by planned size

Native release build of 444ef44, glibc 2.43, THP mode `madvise`, 16 Rayon threads. Each proof ran alone in a fresh 10,240 MiB systemd scope with zero swap. Off sets `GLIBC_TUNABLES=''`. On sets `GLIBC_TUNABLES=glibc.malloc.hugetlb=1`. Each workload alternated off and on three times. All 30 kernel proofs verified against both replayed commitments. Each column lists the runs in order. GNU time measured process wall and peak RSS. The four phase columns come from `census_prove`. Wall also includes certificate loading, replay, serialization and process overhead.

| Init unit | Hint | Wall s | Keygen s | Trace s | Prove s | Verify s | Peak RSS KiB (runs 1 / 2 / 3) |
|---|---|---|---|---|---|---|---|
| 3679 | off | 9.49 / 9.36 / 9.51 | 0.118 / 0.124 / 0.139 | 0.705 / 0.686 / 0.688 | 8.375 / 8.246 / 8.380 | 0.036 / 0.037 / 0.036 | 2,297,064 / 2,296,192 / 2,295,432 |
| 3679 | on | 7.83 / 7.85 / 7.52 | 0.120 / 0.123 / 0.117 | 0.654 / 0.617 / 0.635 | 6.812 / 6.837 / 6.488 | 0.038 / 0.036 / 0.037 | 2,301,008 / 2,302,296 / 2,301,388 |
| 39199 | off | 12.45 / 12.59 / 12.35 | 0.147 / 0.121 / 0.140 | 1.331 / 1.369 / 1.365 | 10.379 / 10.494 / 10.213 | 0.039 / 0.041 / 0.038 | 3,808,932 / 3,809,904 / 3,822,400 |
| 39199 | on | 10.34 / 10.19 / 10.36 | 0.119 / 0.116 / 0.114 | 1.181 / 1.137 / 1.259 | 8.551 / 8.494 / 8.506 | 0.037 / 0.037 / 0.038 | 3,809,192 / 3,960,132 / 3,941,696 |
| 22756 | off | 13.29 / 13.15 / 13.11 | 0.131 / 0.125 / 0.126 | 2.008 / 2.029 / 1.942 | 10.423 / 10.260 / 10.252 | 0.031 / 0.031 / 0.032 | 4,216,872 / 4,220,076 / 4,223,824 |
| 22756 | on | 10.88 / 11.29 / 10.89 | 0.126 / 0.111 / 0.135 | 1.686 / 1.713 / 1.693 | 8.486 / 8.898 / 8.500 | 0.031 / 0.030 / 0.031 | 4,251,924 / 4,243,372 / 4,242,052 |
| 57896 | off | 14.98 / 14.46 / 14.65 | 0.121 / 0.133 / 0.128 | 2.559 / 2.518 / 2.443 | 11.204 / 10.712 / 11.028 | 0.037 / 0.037 / 0.038 | 4,619,216 / 4,618,776 / 4,612,460 |
| 57896 | on | 12.70 / 13.11 / 12.63 | 0.109 / 0.114 / 0.116 | 2.106 / 2.112 / 2.142 | 9.661 / 9.975 / 9.467 | 0.037 / 0.038 / 0.037 | 4,651,996 / 4,661,600 / 4,639,384 |
| 3949 | off | 20.39 / 20.20 / 19.83 | 0.121 / 0.133 / 0.139 | 4.081 / 4.064 / 4.029 | 14.277 / 13.881 / 13.709 | 0.038 / 0.038 / 0.037 | 7,954,552 / 7,944,332 / 7,951,744 |
| 3949 | on | 23.82 / 24.61 / 25.31 | 0.117 / 0.116 / 0.110 | 3.623 / 3.727 / 3.665 | 18.564 / 19.252 / 20.067 | 0.038 / 0.039 / 0.037 | 7,955,084 / 7,970,304 / 7,957,496 |

| Init unit | Actual padded cells | Ordinary batch estimate MiB¹ | Padded-cell estimate MiB² | Mean wall change |
|---|---:|---:|---:|---:|
| 3679 | 21,585,428 | 4,180 | 4,006 | −18.2% |
| 39199 | 37,184,632 | 6,580 | 5,672 | −17.4% |
| 22756 | 57,795,430 | 9,199 | 7,874 | −16.4% |
| 57896 | 67,631,688 | 10,474 | 8,924 | −12.8% |
| 3949 | 88,126,700 | 10,196 | 11,113 | +22.0% |

¹ From the rules and expression rows of the current recording. For 3949, the ordinary plan records 280,308 rules and 131,596 expressions. The timed, retained certificate instead has 543,260 rules and 249,301 expressions, equivalent to 17,908 MiB under the same estimation formula. Its wall times do not characterize the current recording. [Earlier census rows](../init-row-census/units.ndjson.gz)

² Applying the planner's 1,700 MiB reserve and 112 bytes per cell to the measured trace. Materialized plans apply this formula to the repacked piece's own cell count.

The gain persisted at 67.63M cells. At 88.13M, the hint reduced mean trace generation from 4.058 to 3.672 s but increased the proving call from 13.955 to 19.294 s. The harness does not time operations inside that call. These different declarations bracket the observed change of sign. Table mix matters too. For example, 22756 uses 55% more cells than 39199 but has a similar plain proving time.

At 159c27e a kernel gets the hint when its positive batch estimate is **at most 8,704 MiB**. With the padded-cell model that is at most 65,573,449 cells, below the largest observed gain. Ordinary batches use the saved rule-and-expression estimate, which can overshoot the cell-based estimate. For example, the policy forgoes the gain on ordinary 22756. 8.5 GiB is the last half-GiB increment below the 8,924 MiB cell-based estimate of the largest measured gain. At the default 10 GiB budget, batches estimated at 8,705 through 10,240 MiB run plain. The data leave the precise transition within the observed bracket and its behavior at other scope limits open. The cutoff is an allocator decision and does not affect admission or verification.

The isolated PhaseA trials used the same 444ef44 native binary and fixed child files from one two-batch `phase.sh` publication (`target/worker-thp/seed`). Each worker ran alone and reported `created=true`. Fresh link 0 read the first kernel proof, join 2 read both links, and final 2 checked and published the join. The last column comes from cgroup v2 `memory.peak`.

| PhaseA worker | Hint | Wall s | Peak RSS KiB | Scope peak bytes |
|---|---|---|---|---|
| link | off | 7.26 / 7.06 / 7.37 | 2,142,428 / 2,127,044 / 2,125,044 | 2,190,139,392 / 2,174,013,440 / 2,171,772,928 |
| link | on | 6.44 / 5.98 / 6.89 | 2,149,188 / 2,142,808 / 2,144,720 | 2,198,380,544 / 2,189,295,616 / 2,191,642,624 |
| join | off | 10.72 / 10.80 / 11.38 | 4,218,644 / 4,172,064 / 4,214,536 | 4,318,363,648 / 4,270,604,288 / 4,313,989,120 |
| join | on | 9.18 / 9.51 / 9.38 | 4,180,688 / 4,182,652 / 4,192,628 | 4,279,898,112 / 4,281,585,664 / 4,291,657,728 |
| final | off | 1.79 / 1.77 / 1.80 | 507,400 / 507,204 / 506,536 | 513,736,704 / 514,195,456 / 514,064,384 |
| final | on | 1.42 / 1.36 / 1.45 | 540,576 / 540,208 / 540,196 | 548,081,664 / 548,155,392 / 548,028,416 |

Mean wall time fell 11.0% for link, 14.7% for join and 21.1% for final, so all three get the hint. The trials did not establish an isolated certificate-recording gain, so certificate workers inherit the caller's environment. Every stage preserves an explicit caller setting, including the empty string.

To reproduce the kernel comparison, read the admission name for each index from `docs/reports/init-row-census/g7/units.ndjson.gz`. Record 39199, 22756 and 57896 with the native recorder. Use the retained files for 3679 and 3949. For each proof choose a fresh output directory.

```bash
"$VLEAN_BIN/vlean-certify" /root/vlean/target/c3-native-init.ndjson "$cert" --bincode --export "$name"
GLIBC_TUNABLES='' bash docs/reports/proof-optimization/prove.sh "$off_dir" "$cert"
GLIBC_TUNABLES=glibc.malloc.hugetlb=1 bash docs/reports/proof-optimization/prove.sh "$on_dir" "$cert"
```

To reproduce an isolated worker, copy the seed run's `plan.json` and its `kernel/`, `links/` or `joins/` input directory into a fresh run directory. Run each allocator configuration as above around this command.

```bash
RAYON_NUM_THREADS=16 systemd-run --scope -q -p MemoryMax=10240M -p MemorySwapMax=0 \
    /usr/bin/time -f '%e %M' timeout -k 5 590 "$VLEAN_BIN/vlean-plan" worker \
    tests/lean/PhaseA.ndjson "$out" "$stage" "$index"
```


### Verification through the scheduler

The native scheduler trials used 159c27e. The caller left `GLIBC_TUNABLES` unset for policy runs and set it to the empty string for the 3949 controls. Each Init timing covers just the kernel worker invoked by `vlean-plan run`. It replays the certificate, generates and verifies the production proof, checks the planned commitments and publishes the kernel artifact. PhaseA times include planning, the full scheduler run and independent verification with the fixed policy. Its trace time sums both kernel workers.

| Workload | Quiet runs | Wall s | Trace s | Peak RSS KiB |
|---|---:|---|---|---|
| PhaseA, two batches | 2 | 37.07 / 39.53 | 0.015 / 0.018 | 4,183,788 / 4,186,732 |
| 3679 kernel, policy | 2 | 7.70 / 8.39 | 0.684 / 0.682 | 2,302,236 / 2,304,008 |
| Retained 3949 kernel, policy | 2 | 22.08 / 22.00 | 4.293 / 4.389 | 8,339,860 / 8,352,064 |
| Retained 3949 kernel, caller disabled | 1 | 21.89 | 4.399 | 8,336,764 |

The 3679 singleton plan used `--assume --name "$name" --rows 1000000 --memory-mib 10240` and its indexed census coverage record. Its batch estimate was 4,180 MiB. The certificate worker validated the retained bytes. Each repetition started without a kernel proof.

For 3949, ordinary planning with the current recorder produced a different certificate. To exercise the retained certificate through the production worker, make a one-piece recorded plan, then stage the original certificate in a fresh run. The original and the repacked piece pass the same planned occurrence and statement checks. Their respective layouts are 88,126,700 and 87,857,388 padded cells. The recorded plan's piece estimate is 11,085 MiB. Both layouts exceed the 10 GiB planner preflight, so the **plan budget** for this calibration is 12,288 MiB. The **enforced systemd scope** for every timed kernel remains 10,240 MiB with zero swap.

```bash
cert=/root/vlean/target/g7/closing/3949.bin
input=/root/vlean/target/c3-native-init.ndjson
VLEAN_CUT_TARGET_ROWS=1000000 RAYON_NUM_THREADS=16 "$VLEAN_BIN/vlean-plan" \
    cut-recorded "$cert" 1000000 12288 "$input" 3949 "$recorded"
mkdir -p "$out/pieces"
cp "$recorded/plan.json" "$out/"
cp "$cert" "$out/pieces/0.bin"
```

For the Init runs a local `systemd-run` wrapper logged the inherited tunables, set `MemoryMax=10240M` on the actual scope, and inserted GNU time immediately before the worker command. All other arguments and the environment passed through to the real `systemd-run`. Run `RAYON_NUM_THREADS=16 VLEAN_TRACE_TIMINGS=1 "$VLEAN_BIN/vlean-plan" run "$input" "$out"` with the wrapper first on PATH. The first publication produced every proof. Later runs reused only the certificate and already verified downstream artifacts, which the scheduler checked again. The worker logs show a fresh kernel proof each time. The SHA-256 of each input certificate matched the retained file after execution.

All reported measurements used a quiet machine. Repetitions that overlapped another worktree's builds or proofs are excluded throughout, including from the headline table. The one-minute load fell below 2 at minute 14 of a bounded 15-minute wait. Another build began during the explicit-off publication after its kernel had exited. We excluded that entire run and stopped when the load was above 2 after the deadline. One policy repetition remains for each of 3679, the two-batch PhaseA pipeline and retained 3949. Two explicit-off 3949 control repetitions also remain. Every reported 3949 policy launch left the tunable unset. The explicit-off controls used the empty string. The available worker timings do not establish a three-run performance comparison. All reported PhaseA independent verifications matched the seed output byte for byte.

With `CARGO_PROFILE_RELEASE_DEBUG=0 RAYON_NUM_THREADS=16 RUST_TEST_THREADS=2`, `cargo test --locked --release -p vlean-plan` passed 29 tests with one existing ignored production test. `cargo test --locked --release -p vlean-join judgment_boundary_production_key_pins` passed the unedited all-layer pin test. The [pair review](../reviews/proof-optimization-worker-huge-pages.md) checked the decision, caller overrides and the raw crossover and worker measurements. The report distinguishes the retained and current 3949 estimates and makes historical allocator settings explicit. The run directories, timing logs, recordings and wrapper under `target/worker-thp/` are disposable after the remaining repetitions.


## Canonical kernel traces

The production trace builder visits distinct requests in lexicographic order of
canonical BabyBear limbs. In fresh processes at 16 threads the complete framed
trace stream matched on two runs of every input. Both boundary commitments also
matched `kernel-public-values.tsv`. Build and check from the repository root with
`CARGO_PROFILE_RELEASE_DEBUG=0 cargo build --locked --release -p vlean-plan --example trace_bytes`
and `RAYON_NUM_THREADS=16 GLIBC_TUNABLES=glibc.malloc.hugetlb=1 target/release/examples/trace_bytes "$cert" | sha256sum`
under `set -o pipefail`. The example writes generation time and commitments to stderr.

| Certificate | Complete trace SHA-256 |
|---|---|
| `3679.bin` | `e34d6dc9dbedbfc1cce92db1db0796f50117b009d4d812bc20e39b7393304606` |
| `3949.bin` | `dae97b238afe2a14dba1ff4db5bc3f71255c6138801a9e943f85c66b6cc452cf` |
| `41e1ba6c11f6cba90d5b676e161fe50d16c22934415594881c01f69617fb8916.bin` | `bd421a4a44ed1d83546223fd492a833b0d2d2593d70b0c15aeff0d09bbdf3edc` |
| `7022080967c9ddf70421684260e13e7715afb598439294cc09d5321d72be6748.bin` | `7c9219a8304fea8ef3f067098324ed3d1a677ce1c66169be18dea126fbf8e0b5` |

Join proofs have two independent sources of byte variation with fixed child files.
The pinned OpenVM recursion EqBits witness generator traverses a randomly seeded
map of evaluations when writing its main trace (`df4e8c5:crates/recursion/src/stacking/eq_bits/trace.rs`,
lines 41 and 121–127). The production duplex sponge also grinds with Rayon's
`find_any` in `a6b4761:crates/stark-backend/src/transcript/traits.rs`, lines 74–88.
Any valid nonce can win, enters the proof and affects subsequent challenges.
Both mechanisms live in dependencies. Independent verification and replay
check the theorem and commitments across runs.

## Trace-generation experiments

Native release, glibc THP, 16 Rayon threads. Each entry gives mean generation
seconds on 3679 and 3949 from independent `trace_bytes` processes. The timed
region runs from entry to `traces_owned` to its return and excludes serialization
and hashing. Every repetition also checked the four SHA-256 digests above and
both public commitments on each input.

| Technique | Prior 3679 / 3949 s | Trial 3679 / 3949 s | Decision |
|---|---|---|---|
| Count only newly generated dependent lookup tables | 2.018 / 11.930 | 1.435 / 7.441 | Keep |
| Evaluate only symbolic dependencies of kernel interactions | 1.435 / 7.441 | 0.945 / 5.825 | Keep |
| Defer provider writes until the trace has been read | 0.945 / 5.825 | 0.979 / 6.114 | Drop |
| Reuse the common interior padding witness row | 0.945 / 5.825 | 0.888 / 5.667 | Keep |
| Hash lookup messages with FxHash | 0.888 / 5.667 | 0.745 / 4.896 | Keep |
| Reuse message buffers for lookup hits and provider probes | 0.745 / 4.896 | 0.753 / 4.793 | Drop |
| Build independent kernel tables and count lookups in parallel | 0.745 / 4.896 | 0.655 / 3.856 | Keep |

Each prior entry is the preceding retained implementation's measurement. The
selection rule used the unweighted mean percentage reduction across the two
Init inputs, requiring at least 1% and allowing at most 3% regression on either
input. Each mean uses two runs. Padding's 3679 trial ranged from 0.833 to 0.942 s,
so its estimated gain on that input is imprecise. Reusable buffers gained 2.1%
on 3949 but missed the combined threshold. Logs label the buffer experiment
`hash` and the FxHash implementation `hasher`.

At eeacfe8, all 12 final comparisons (four certificates × 1, 8 and 16 threads)
matched both public commitments and the B trace digests. The production prover
verified 3679 and 3949, and the independently verified PhaseA publication matched
the preceding plain build. The provider assignment still takes a zeroed trace
snapshot so that eligibility and wrap-around reads see the original rows.

## Four-batch scheduling

Set `VLEAN_WORKER_SLICE` to a systemd slice with a finite `MemoryMax`. The
scheduler reads its limit in MiB as the aggregate memory budget. Set
`RAYON_NUM_THREADS` to the total thread budget to split between paired workers.

On the final native witness implementation, `VLEAN_ROWS=48 phase.sh` took
75.91 s sequentially. A two-worker pilot using 8 Rayon threads per job
took 61.92 s. The opt-in production scheduler took 63.20 s
(16.7% below serial) with `RAYON_NUM_THREADS=16` and
`VLEAN_WORKER_SLICE` naming a 20 GiB systemd slice. All three fresh directories
verified the same four-batch root. Repeating `vlean-plan run` in the production
directory validated and reused all 16 artifacts.

The kernel enforces the slice's aggregate memory limit across worker scopes,
including scopes in overlapping runs. The scheduler admits a pair only if the
two hard scope limits fit, and waits for both jobs while holding the run lock.
Each worker inherits the open lock file. Kernels finish before links. First-layer
joins can run together once every link exists. Other joins follow the validated
plan order, and the final worker checks the planned root. Peak process RSS for
parallel jobs is a per-process statistic. During the paired run the live slice's `memory.max` was
21,474,836,480 bytes and both child scopes had `memory.max` 10,737,418,240 bytes.
Both workers held the run lock on file descriptor 0. The aggregate peak sample
came after the transient slice exited, so no aggregate peak RSS is reported.

Admission uses the slice's own configured limit and the jobs in the current run.
Use a slice sized within its ancestor limits. Two runs sharing the slice may
trigger a cgroup memory kill if their combined charge reaches the limit. Before reducing `--rows`, check whether the aggregate slice limit stopped the worker even though its own scope had memory available. There
is no cross-run queue. Duplicate boundary paths carry the same verified
statement, and atomic rename always publishes a complete proof.

### Step 3 changes and review dispositions

| Item | Production or test changes | Pair review and disposition |
|---|---|---|
| A | `ef601a7` pipeline retry, `6f0a761` checked level resolution, `4205cb5` worker environment and harness defaults. The focused scheduler and loader tests both passed. | Shared failure deliberately retries every batch and rechecks any completed files. THP measurements used fixed plain-then-advised order. Caller-supplied tunables take precedence. Other malformed expression/name parser cases predate the level regression and were outside the repair. [Review](../reviews/proof-optimization-step3-a.md). |
| F | `dfeb4d4` archives both reviews, `67e0dce` registers the mutation test and documents helper obligations, `f10619a` checks inactive tie cofactors, `93cba7c` archives the algebra review. | All 767 observed free cell/row pairs matched the two lists. Inactive product operands may still be read with a zero cofactor. No circuit edits were needed. The algebra review's row-equivalence claim is conditional on the layouts fitting the backend's capacity bounds. [Mutation review](../reviews/proof-optimization-step3-f.md), [algebra review](../reviews/proof-optimization-step2-algebra.md). |
| B | `613886c` orders bus messages and frames production traces, `6e0dbde` tests canonical ordering at the shared API. | The new digests supersede the historical nondeterministic baseline. Other pinned hash tables use deterministic insertion and hashing. Both identified join mechanisms live upstream. [Design consultation](../reviews/proof-optimization-step3-design.md), [implementation review](../reviews/proof-optimization-step3-b.md). |
| C | `0798fc1` incremental counts, `51c0ffb` DAG pruning, `ee588af` padding, `57fd48f` FxHash, `eeacfe8` parallel table work. Rejected trials are `2a1ccfc` (deferred writes) and `0cef75c` (reusable keys). | Edited preexisting tables trigger a full recount. Pruning uses the backend DAG's topological order. Exact field sums and sorted request extraction permit parallel counts while provider assignment preserves first-eligible order. [Implementation and timing review](../reviews/proof-optimization-step3-c.md). |
| D | `9bcf70d` adds opt-in bounded pairs, validation and a failure-drain test. | The run lock, individual hard limits, aggregate hard limit, dependency barriers and final verification were checked. The live limit observation corrects an expired slice sample. [Scheduler review](../reviews/proof-optimization-step3-d.md). |
| E | `1ba1153` adds optional trace timing to the pipeline benchmark. | The final measurements use this production source. Subsequent commits affect test fixtures and reporting only. The end-to-end comparison below gives the individual runs. [Final review](../reviews/proof-optimization-step3-e.md). |

The permanent mutation sweep uses two PhaseA fixtures and InitSelected. It
checks eight expression-2 rows, two live rows each of inst-app, red-app and
red-beta, an inst-app padding row and six positions from each range table.
For each cell it tries the original value plus one, zero and 2^30 + 7, skipping
unchanged values. Each attempted change must satisfy the local constraints
and preserve the bus multiset exactly when its allow-list predicate holds.

## End-to-end comparison

| Source and configuration | 3679 proof wall s | 3679 maximum KiB | PhaseA two batches wall s | PhaseA maximum KiB |
|---|---|---:|---|---:|
| Original 79c9f3f, generic | 27.39, 27.34 | 3,687,800 | 122.00, 113.95 | 4,202,096 |
| Step 1 398f744, generic (independent verification) | 29.70, 29.85 | 3,644,660 | 119.38, 117.89 | 4,179,056 |
| Step 1 398f744, native (independent verification) | 14.30, 14.67 | 3,639,976 | 54.11, 54.20 | 4,175,676 |
| Step 2 ecd4b02, native | 11.65, 11.32 | 2,285,044 | 45.48, 44.57 | 4,219,988 |
| Step 3 1ba1153, generic + glibc hint | 20.63, 20.72, 21.06 | 2,304,192 | 96.25, 95.34, 93.63 | 4,200,716 |
| Step 3 1ba1153, native + glibc hint | 7.77, 7.69, 8.07 | 2,306,232 | 37.63, 37.51, 36.82 | 4,185,520 |

The final harness used three fresh `unit.sh` and `phase.sh` runs per build and one `prove.sh` run for 3949 per build. The native build used the repository default and the generic build used `RUSTFLAGS=''` in a separate target directory. Both used the then-default allocation hint. To reproduce those historical rows, set `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` explicitly for all three harness scripts, including the direct 3949 proof and the whole PhaseA command. PhaseA trace time sums its two fresh kernel workers. Wall time includes independent verification. RSS for a publication is the largest per-process high-water mark.

| Final build / workload | Wall s | Trace generation s | Peak RSS KiB by run |
|---|---|---|---|
| native / 3679 K | 7.77, 7.69, 8.07 | 0.624, 0.593, 0.624 | 2,306,232, 2,302,560, 2,303,252 |
| native / 3679 record | 10.88, 11.22, 11.40 | — | 707,304, 708,252, 706,188 |
| native / PhaseA | 37.63, 37.51, 36.82 | 0.016, 0.015, 0.017 | 4,185,520, 4,179,264, 4,181,912 |
| native / 3949 K | 26.43 | 3.606 | 7,958,896 |
| generic / 3679 K | 20.63, 20.72, 21.06 | 0.625, 0.644, 0.642 | 2,304,192, 2,303,368, 2,304,048 |
| generic / 3679 record | 12.93, 13.34, 13.07 | — | 710,076, 713,964, 712,244 |
| generic / PhaseA | 96.25, 95.34, 93.63 | 0.016, 0.017, 0.017 | 4,182,636, 4,176,692, 4,200,716 |
| generic / 3949 K | 40.37 | 3.725 | 7,970,304 |

All six new 3679 recordings matched the retained SHA-256, and all PhaseA certificates and independent verifier outputs matched the plain A3 run byte for byte. All 3949 and 3679 proofs verified against both replayed public commitments. A final rebuild of the comparison example repeated all twelve checks. At 1, 8 and 16 threads, the complete trace hashes matched 613886c and the logged import and export commitments matched `kernel-public-values.tsv` for all four inputs (`target/step3/audited-traces.log`).

### Step 3 release workspace suite

`CARGO_BUILD_JOBS=8 CARGO_PROFILE_RELEASE_DEBUG=0 RAYON_NUM_THREADS=16 RUST_TEST_THREADS=2 cargo test --locked --release --workspace` completed in isolation.
Across 54 targets, **511 passed, 0 failed, 7 ignored**.
The first invocation stopped compiling the circuit test target because three hand-built
request maps still used the previous hasher. Test-only commit `babdb7e` corrected
their type inference before the complete rerun. The all-layer production key pins,
mutation sweep, lookup order, level-reference rejection, fallback and paired-error
drain tests all passed. The pins and recorded public commitment files match e4aa96f.
A separate cross-check verified the first native PhaseA publication with the portable
verifier and the first portable publication with the native verifier.

The disposable directory for this step is `target/step3/`, including the generic
build, temporary experiment drivers, logs, certificates and publications. The
native Cargo outputs under `target/release/` can be retained for reuse. The
read-only Init export and retained certificates are inputs to these measurements.

## Integration verification

On the merged producer and test sources at `66d5e1e`, the native release
workspace build passed. The production pin test passed and all eight regenerated
PK/VK files for K, L, J0 and J matched the sizes and SHA-256 hashes in
[kernel-key-files.json](kernel-key-files.json). The kernel uses 151 distinct
bus indices (0–150). The `vlean-join` `keys` example at `dbbc065` regenerated
the [inventory and pin record](kernel-keys.json) byte for byte.

| Native workload | Wall s | Peak RSS KiB | Check |
|---|---:|---:|---|
| Unit 3679 recording | 11.33 | 709,340 | Certificate matched the retained SHA-256 |
| Unit 3679 proof | 7.73 | 2,303,540 | Both replayed public commitments matched |
| Two-batch PhaseA | 38.03 | 4,189,164 | Independent unconditional verification of `useAxiom` |

The PhaseA total comprised 0.22 s planning, 36.35 s running and 1.46 s
verifying. The 3679 `trace_bytes` stream matched the canonical SHA-256
`e34d6dc9dbedbfc1cce92db1db0796f50117b009d4d812bc20e39b7393304606`.

The focused negative filter passed 69 tests. The integration run passed 512
workspace tests across 54 targets, with 0 failures and 7 ignored. It included
the two-worker error test and the strengthened mutation sweep. With test-profile
debug assertions enabled, the canonical-order test, the unprovided-lookup
negative test and the mutation sweep also passed.

The [integration review](../reviews/proof-optimization-integration.md) and
[design cold read](../reviews/proof-optimization-design-cold-read.md) informed
the distinction between standalone and grouped interaction slots, the scope of
producer key reuse and the fixed widths of the production key. The
[independent prover verification](../reviews/proof-optimization-step3-verification.md)
prompted the 3949 comparison, the converse mutation checks, worker diagnostics
and the dependency-order assertions. The [final cold read](../reviews/proof-optimization-final-cold-read.md)
checked the six raw runs and the code changes. Its remaining requests are
reflected in the width, cutoff and decision-source wording, the generated bus
count and the verification results above.

### Independent final verification

Across 54 targets, 513 workspace tests passed, 0 failed and 7 were ignored.
The additional test since the integration run checks the huge-page policy.
The SHA-256 hashes of all eight regenerated key files matched the recorded
values. Units 3679 and 3949 reproduced their trace digests at 1, 8 and 16 threads,
and a portable verifier accepted a native proof. One quiet-machine run each
took 8.20 s for the unit 3679 proof and 37.50 s for two-batch PhaseA. Machine
load prevented three-run timing comparisons and a quiet timing for unit 3949.
The report records the design findings before the documentation corrections.
[Archived verification report](../reviews/proof-optimization-final-verification.md)
