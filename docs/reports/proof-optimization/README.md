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
