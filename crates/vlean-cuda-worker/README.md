# Prove kernel batches on CUDA

This worker reads a finished VLean plan, builds each kernel trace on the CPU and proves it with OpenVM's CUDA backend. One process keeps one device key resident across all its batches. It checks the kernel key against the production pin, checks the planned shape and public roots, and verifies each proof on CPU before publishing it atomically. Link, Join and publication still run in the ordinary CPU pipeline.

## Run on one GPU

Use a Linux systemd host for planning and publication. Build the CPU tools and the GPU process separately. Set `CUDA_ARCH` to match your device. The example uses an RTX 5090 with the CUDA 13.3 toolkit. When building for a different CPU, set `RUSTFLAGS="-C target-cpu=x86-64-v3"` for both builds on a compatible x86-64 host.

```sh
cargo build --release --locked -p vlean-cli -p vlean-record
CUDA_ARCH=120 cargo build --release --locked -p vlean-cuda-worker --features cuda
out=$(mktemp -d)
input=tests/lean/PhaseA.ndjson
target/release/vlean-record "$input" "$out/input.vreg" 4 --partition-size 3
target/release/vlean plan "$input" --registry "$out/input.vreg" --work-dir "$out/run"
CUDA_VISIBLE_DEVICES=0 target/release/vlean-cuda-worker "$out/run"
target/release/vlean prove "$input" --registry "$out/input.vreg" --work-dir "$out/run" \
    -o "$out/result.vlean"
```

Use the same CPU executable, export, registry and budgets for planning and publication. The run binding includes the CPU executable digest. The CUDA allocator initializes before `main`, so select the GPU before launching the worker. A missing driver or device may terminate the process before it can report a JSON error.

Run the [acceptance check](../../scripts/check-cuda-prover.py) for a fresh plan, independent verification and a wrong-address negative test. It checks the proof hashes and reuse events because the ordinary CPU pipeline can rebuild invalid proofs. An existing CPU-only binary from the same verifier revision can be supplied with `--cli`.

```sh
CUDA_VISIBLE_DEVICES=0 python3 scripts/check-cuda-prover.py
```

## Transfer a plan to a GPU host

The offline step does not use systemd. The plan's host memory budget and shape checks still apply. The worker does not create its own memory scope, so provision sufficient RAM and use an outer container or scope to bound the process. It runs one batch at a time. Device memory is additional to the host budget.

After planning finishes, stage a private directory on the GPU host containing `plan.json`, `plan.sha256`, `binding.json`, `jobs/` and `certificates/` (including sidecars and cut pieces). Preserve their relative names and contents. These inputs include witness data. Use a host authorized to receive it. The registry and original export stay on the planning host.

Run the worker on that directory. Bring back only the expected regular `kernel/<key>.proof` files to the original run. Keep the CPU host's own plan and verification inputs. Run `vlean prove` there and verify the resulting claim against the export. For split-host testing, the acceptance script's `--worker` may point to a launcher that takes a local work directory, stages these inputs, runs the GPU worker and returns the proofs.

## Failure and resume

The worker holds the run lock. A valid existing proof is verified and reused, including when several batches share the same kernel key. An invalid existing proof requires its certificate for rebuilding. Missing inputs or a failed device proof stop the command. No unit is excluded. Repair a damaged input on the planning host or restore it from an intact copy. Rerun the worker on the same directory to reuse completed proofs.

The worker writes JSON lines. `cuda_key` reports device setup. `cuda_kernel` reports active AIRs, cells and device allocations. `job` reports phase times and whether a proof was created. `cuda_run` reports totals since entry into the worker thread, excluding process and CUDA constructor startup. The allocation peak is the maximum reported by the OpenVM allocator across phases. Driver allocations and reserved pool memory can raise total VRAM use further.
