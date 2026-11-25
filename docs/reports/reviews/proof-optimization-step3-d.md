# Review of commit 9bcf70d (paired proof workers in a systemd slice)

I found no correctness or soundness defects. The paired scheduler keeps the proof dependencies intact and still runs the final check. I didn't build or run anything; this is from reading the code.

## Memory limits
- **Shared slice limit:** `worker_slice` (`pipeline.rs:584`) reads the slice's `MemoryMax` from systemd. If it is `infinity` or unset, the run stops with an error. The value is rounded down to MiB, which errs on the safe side. Two workers run together only when each one's limit is at most half the slice (`scope_mib ≤ m/2`) and there are at least 2 threads. With a 20480 MiB slice and 10240 MiB workers this is allowed exactly, which matches the live values you saw (21474836480 for the slice, 10737418240 for each worker).
- **Each worker's own limit:** every worker started under a slice is checked to fit within the whole slice, and keeps its own `MemoryMax` and `MemorySwapMax=0`. The worker-side `memory.max` check in `timed_worker` is unchanged.
- **Note 1 (not a bug):** the slice limit is enforced by the kernel killing processes for using too much memory, not by waiting for room. If two runs overlap in the same slice, one can push the other past the limit. The killed kernel job then fails with the "memory limit, reduce batch" advice, which is misleading in that case. The docs say "kernel enforces … across overlapping runs", which is true, but they could also say that the result is a failure rather than a wait.
- **Note 2:** the scheduler only reads the slice's own `MemoryMax`. If a parent slice has a tighter limit, it won't see it. That is the operator's setup to get right.

## Order of independent jobs
- **Kernels, then links:** each stage is a full barrier, the same as the old sequential order. A link for batch i reads only kernel i (`:274`).
- **Kernel files:** kernel proofs are stored under a name derived from the batch boundaries (`kernel/{key}.proof`). If two batches had the same boundaries, both paired workers would write the same file. That is harmless: `publish` writes to a temporary file named with the process id and then renames it, both copies are identical valid proofs, and duplicate derivations are acceptable.
- **First-layer joins:** `ready_first_layer` picks layer-1 nodes whose children are all links. Those joins read only link proofs, which all exist after the barrier, plus `prefix`, which comes from the plan and manifest only. So no two of them in a pair depend on each other.
- **Remaining joins:** they run sequentially in plan order, skipping the first-layer joins already done. `validate_plan` enforces that every child comes before its parent, so this order is safe. The condition is recomputed for each node, which is cheap and consistent.
- **Final check:** `job("final", last)` is unchanged. It reloads `joins/{last}.proof` and checks it against the planned root with `verify_root`. This covers the case where the last node was itself a paired first-layer join.
- Certificate stages still run one at a time.

## Lock, failures, and resuming
- **Both jobs finish before an error is returned:** in `paired_jobs`, the right job runs on the current thread and the left thread is joined before either result is returned. A failure on either side therefore waits for its partner. The scoped thread also guarantees the join on a panic, and the lock is released only after that. The unit test checks that the third item is never started.
- **Lock held through a crash:** `lock_run` uses `File::try_lock`, which on Linux is `flock` and tied to the open file description. Each worker receives a duplicate of that description (`try_clone`) as its standard input, so the lock stays held while any worker is alive even if the launcher dies. This matches the fd 0 you observed. A resumed run fails fast with "run already active" instead of racing the old workers.
  - **Gap:** this protection applies only when a slice is configured. Without a slice, a worker left running after the launcher dies is not covered. That was already true of the sequential mode.
- **Resuming:** artifacts are published by an atomic rename and checked again by `ensure_proof`. If one job of a pair fails, its partner's finished artifact is reused on the next run.

## Docs and benchmark numbers
- 75.91 s sequential, 61.92 s for the pilot and 63.20 s for production are recorded consistently. 63.20 s is 16.7% below serial, and that arithmetic is correct.
- The block in 9bcf70d that showed `MemoryPeak=[not set] / MemoryMax=infinity` came from reading the slice after it had been released. It contradicted the 20 GiB claim. Commit 5b60699 already replaces it with the live `memory.max` values and the fd 0 observation, and states that no aggregate peak is reported. That correction is accurate.

**Verdict:** the change is sound. The only follow-up I'd suggest is a sentence in the docs saying that an overlapping run in the same slice shows up as a memory kill rather than a wait.
