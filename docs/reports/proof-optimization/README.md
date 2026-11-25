# Proving performance

Run these commands from the repository root. The measurements use the pinned release toolchain, debug information disabled, 16 Rayon threads and an AMD EPYC Rome with AVX2 on Linux. GNU time records elapsed seconds, maximum RSS in KiB, user seconds and system seconds. The pipeline total is the sum of plan, scheduler and independent verification wall times. Runs use fresh directories. K and the scheduler workers run in systemd scopes with cgroup v2 memory accounting.

```bash
s=docs/reports/proof-optimization
export CARGO_TARGET_DIR="$PWD/target/bench-build-generic"
export VLEAN_BIN="$CARGO_TARGET_DIR/release"
# Set an empty flag list for the generic build.
RUSTFLAGS='' bash "$s/build.sh"
mkdir -p target/bench
for i in 1 2; do
    bash "$s/unit.sh" "target/bench/generic-unit-$i"
    bash "$s/phase.sh" "target/bench/generic-phase-$i"
done
```

Set `VLEAN_INPUTS` to the directory containing the pinned `c3-native-init.ndjson` export and `g7/closing/3679.bin` to override the default `/root/vlean/target`. Recording checks the certificate against the retained SHA-256. For just the proof run, use `bash "$s/prove.sh" target/bench/proof-1`. The PhaseA benchmark checks a fixed expected root, theorem and axiom policy with a separately invoked verifier. Set `VLEAN_ROWS=48` for the four-batch fixture. Set `VLEAN_BIN` to select another build's release directory.

| Source/configuration | Unit 3679 wall (s) | Peak RSS (KiB) | Record (s) | PhaseA two batches (s) |
|---|---:|---:|---:|---:|
| Earlier engineer’s measurement (see below), 79c9f3f | 28.44, 28.50 | 3,687,192–3,689,204 | 15.66 | 118.13 |
| 0. Fresh generic, 79c9f3f | 27.39, 27.34 | 3,687,800, 3,687,736 | 15.38, 15.56 | 122.00, 113.95 |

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
| glibc THP | 17.57, 12.47, 11.09 | 3696644 | 45.56, 45.29 | 4201748 | Unit mean missed 3% |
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
