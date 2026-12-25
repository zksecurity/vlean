# GPU proving

The GPU pipeline starts from the shared recorder's registry and its original Lean export. It has its own planner, witness generator, CUDA worker and publisher. The CPU CLI can verify the result independently. No systemd service is required.

## Run on one GPU

Use a CUDA toolkit and driver that support your device. The example uses an RTX 5090, CUDA 13.3 and 16 host threads. Build the host tools and CUDA binary in separate Cargo invocations. OpenVM initializes CUDA before `main`, and the recursion feature selects device-specific implementations. Keep it out of the CPU build.

```sh
cargo build --release --locked -p vlean-cli -p vlean-record -p vlean-gpu-plan
CUDA_ARCH=120 cargo build --release --locked -p vlean-cuda-worker --features cuda-recursion
export RAYON_NUM_THREADS=16
out=$(mktemp -d)
input=tests/lean/PhaseA.ndjson
target/release/vlean-record "$input" "$out/input.vreg" 4 --partition-size all
target/release/vlean-gpu-plan plan --registry "$out/input.vreg" --export "$input" \
    --output "$out/work" --device-mib 29696 --host-mib 46080
CUDA_VISIBLE_DEVICES=0 target/release/vlean-cuda-worker "$out/work" --recursive
target/release/vlean-gpu-plan publish --plan "$out/work" --export "$input" \
    --output "$out/result.vlean"

v=target/release/vlean
address=$("$v" hash polyId --export "$input")
"$v" open "$out/result.vlean" polyId -o "$out/result.vclaim"
"$v" verify "$out/result.vclaim" --address "$address" --no-axioms \
    --strict-publication "$out/result.vlean" --export "$input"
```

The example claim is axiom-free. Choose a declaration and verification policy appropriate to your export. Use a new directory for each plan and a new filename for each publication.

## Stream certificates directly to the GPU worker

For a fresh run, the following command combines planning and recursive proving. The positional budgets are device MiB and host MiB, in that order. Publish and verify as above.

```sh
CUDA_VISIBLE_DEVICES=0 target/release/vlean-cuda-worker "$out/streamed" \
    --stream "$out/input.vreg" "$input" 29696 46080
```

The planner hands over one replayed certificate at a time and may plan the next batch during proving. Keep additional host memory free for planning. This mode has one witness in flight regardless of `VLEAN_GPU_PREPARE_JOBS`. The output directory must be new. After the planner seals it with `plan.sha256`, the ordinary `--recursive` command can resume from disk. If the run failed before sealing, start in a new directory. No publication can be produced from an unsealed plan.

## Size and schedule batches

Choose a registry partition size large enough for sharing. A batch stays within one partition and contains whole units. For a small export use `all`. For larger ones, start with 2,048 or 4,096 units per partition and measure. The planner tries large contiguous prefixes and shrinks them as needed. Its fit tests cover padded trace sizes, interaction bounds, the Link boundary and separate host and device estimates. Budget values are MiB. They include reserves for fixed costs. They are estimates and do not enforce an operating system memory limit. Planning can transiently hold several certificates. Leave additional headroom.

The worker defaults to one witness at a time. To overlap host work for adjacent batches, set `VLEAN_GPU_PREPARE_JOBS=2` on the worker. The sum of their estimated host reservations must fit the plan's host budget. Device proofs still execute sequentially, with one resident key per active proof stage. Large batches can consume the whole reservation. Compare wall times on the same plan, because durations of concurrent jobs overlap.

The current planner requires an empty base and complete coverage. It stops on unsupported input or a single unit that exceeds the budget. It does not divide units, drop declarations, or retry on CPU. Registry boundaries and different legal batch layouts can change the publication root.

## Check and resume

The worker holds the plan lock, verifies each proof on the host and uses atomic file replacement. A rerun verifies and reuses valid proofs. It preserves rejected bytes as `*.invalid.N` and rebuilds that job. File errors, failed device work or bad new proofs stop the run. To move a job between hosts, keep a private copy of the complete plan directory. Certificates and boundaries contain witness data. The publisher checks the export digest, reconstructs the layout and authenticates the final proof.

```sh
CUDA_VISIBLE_DEVICES=0 python3 scripts/check-cuda-prover.py --check-traces --check-repair
CUDA_VISIBLE_DEVICES=0 python3 scripts/check-cuda-prover.py --stream --check-traces --check-repair
CUDA_ARCH=120 cargo test --release --locked -p vlean-cuda-worker --features cuda-recursion
CUDA_ARCH=120 cargo clippy --release --locked -p vlean-cuda-worker \
    --features cuda-recursion --all-targets -- -D warnings
cargo test --release --locked -p vlean-gpu-witness -p vlean-gpu-plan
```

The script uses four PhaseA batches, checks every proof's reuse and hash, optionally damages one cache entry, then verifies a claim and tests a wrong address. Use `--cli` to point at a previously built verifier. `VLEAN_CHECK_DEVICE_TRACE=1` enables per-cell comparison of the three device-generated kernel tables against the host reference. Leave it unset for timing.

The worker emits JSON lines. `kernel_witness` measures host stages. `poseidon_trace` and `range_trace` are part of upload. `cuda_kernel` and `cuda_recursion` report device allocations. Driver and pool reservations can raise the sampled VRAM peak. `cuda_run` covers the kernel stage and `cuda_recursion_run` covers recursion. Time the entire process to include CUDA startup.

## Multiple devices

The `cuda` feature alone supports K proofs. To distribute them, use a separate plan copy per device and run `CUDA_VISIBLE_DEVICES=0 vlean-cuda-worker COPY_0 --shard 0/2` and `CUDA_VISIBLE_DEVICES=1 vlean-cuda-worker COPY_1 --shard 1/2`. A hash of the proof key assigns each batch. Duplicate keys stay on one device. The assignment can be uneven. Account for aggregate host RAM and thread use.

Collect the expected `kernel/*.proof` files in one complete plan and run the worker with `--recursive` there. It verifies all cached K proofs, builds any missing ones and proves Link and Join. Collection is manual. Only single-device hardware has been benchmarked.
