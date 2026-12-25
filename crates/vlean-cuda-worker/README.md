# Prove kernel batches on CUDA

This worker reads a finished VLean plan, builds each kernel trace on the CPU and proves it with OpenVM's CUDA backend. One process keeps one device key resident across all its batches. It checks the kernel key against the production pin, checks the planned shape and public roots, and verifies each proof on CPU before publishing it atomically. Link, Join and publication still run in the ordinary CPU pipeline.

## Run on one GPU

Use a Linux systemd host for planning and publication. Build the CPU tools and the GPU process separately. Set `CUDA_ARCH` to match your device. The example uses an RTX 5090 with the CUDA 13.3 toolkit. When building for a different CPU, set `RUSTFLAGS="-C target-cpu=x86-64-v3"` for both builds on a compatible x86-64 host.

```sh
cargo build --release --locked -p vlean-cli -p vlean-record
CUDA_ARCH=120 cargo build --release --locked -p vlean-cuda-worker --features cuda
out=$(mktemp -d)
input=tests/lean/PhaseA.ndjson
target/release/vlean-record "$input" "$out/input.vreg" 4 --partition-size all
set -- "$input" --registry "$out/input.vreg" --work-dir "$out/run" \
    --rows 16777216 --memory-mib 10240
target/release/vlean plan "$@"
CUDA_VISIBLE_DEVICES=0 target/release/vlean-cuda-worker "$out/run"
target/release/vlean prove "$@" -o "$out/result.vlean"
```

Use the same CPU executable, export, registry and budgets for planning and publication. The run binding includes the CPU executable digest. The CUDA allocator initializes before `main`, so select the GPU before launching the worker. A missing driver or device may terminate the process before it can report a JSON error.

Run the [acceptance check](../../scripts/check-cuda-prover.py) for a fresh plan, independent verification and a wrong-address negative test. It checks the proof hashes and reuse events because the ordinary CPU pipeline can rebuild invalid proofs. An existing CPU-only binary from the same verifier revision can be supplied with `--cli`.

```sh
CUDA_VISIBLE_DEVICES=0 python3 scripts/check-cuda-prover.py
```

## Size batches before assigning devices

Prefer the largest whole-unit batches that fit. Within a batch the planner can share derivations and resolve imports locally. Each additional K also adds a Link and can add Join work. A worker cannot merge batches after planning.

- Use `--partition-size all` for small exports. For larger inputs choose the largest registry partition that recording and planning memory permit. K cannot span registry partitions.
- Set `--memory-mib` to a host budget available on both machines. Leave room for other processes. The planner still uses CPU memory estimates, including padding and GKR, even for GPU runs. VRAM is separate. Measure it on representative large batches before increasing this budget.
- The example and acceptance script use the live recording ceiling of 2²⁴ rows so the usual 250,000-row CLI default does not constrain packing. The planner still estimates fit and checks the actual trace and interaction limits. Override `--rows` for a lower cap. Use a fresh work directory when changing budgets.

On the same 3,450 Init units and registry, `--rows 2000000 --memory-mib 28672` reduced the default plan from 24 to 7 K proofs. The [measurements](../../docs/gpu-proving.md) break down the cost.

## Device assignment

Use the unsharded invocation above on one GPU. For several GPUs, give each process a private copy of the same finished plan and a distinct visible device. Each worker locks its own directory.

```sh
CUDA_VISIBLE_DEVICES=0 vlean-cuda-worker run-0 --shard 0/2 &
first=$!
CUDA_VISIBLE_DEVICES=1 vlean-cuda-worker run-1 --shard 1/2 &
second=$!
wait "$first" && wait "$second"
```

The zero-based index is the first eight SHA-256 bytes of the ASCII proof key interpreted as a little-endian integer modulo the worker count. This assigns existing proofs without changing any batch boundary. Duplicate keys stay together. Work per device may vary. Each copy needs all descriptors and at least the certificates assigned to it. Collect the union of expected proof files into the original run before resuming on CPU. There is no automatic collector.

## Transfer a plan to a GPU host

The offline step does not use systemd. The plan's host memory budget and shape checks still apply. The worker does not create its own memory scope, so provision sufficient RAM and use an outer container or scope to bound the process. It runs one batch at a time. Device memory is additional to the host budget.

After planning finishes, stage a private directory on the GPU host containing `plan.json`, `plan.sha256`, `binding.json`, `jobs/` and `certificates/` (including sidecars and cut pieces). Preserve their relative names and contents. These inputs include witness data. Use a host authorized to receive it. The registry and original export stay on the planning host.

Run the worker on that directory. Bring back only the expected regular `kernel/<key>.proof` files to the original run. Keep the CPU host's own plan and verification inputs. Run `vlean prove` there and verify the resulting claim against the export. For split-host testing, the acceptance script's `--worker` may point to a launcher that takes a local work directory, stages these inputs, runs the GPU worker and returns the proofs.

## Failure and resume

The worker holds the run lock. A valid existing proof is verified and reused, including when several batches share the same kernel key. An invalid existing proof requires its certificate for rebuilding. Missing inputs or a failed device proof stop the command. No unit is excluded. Repair a damaged input on the planning host or restore it from an intact copy. Rerun the worker on the same directory to reuse completed proofs.

The worker writes JSON lines. `cuda_key` reports device setup. `cuda_kernel` reports active AIRs, cells and device allocations. `job` reports phase times and whether a proof was created. `cuda_run` reports totals since entry into the worker thread, excluding process and CUDA constructor startup. The allocation peak is the maximum reported by the OpenVM allocator across phases. Driver allocations and reserved pool memory can raise total VRAM use further.
