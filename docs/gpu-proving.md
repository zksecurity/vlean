# GPU proving from the recorded DAG

See the [build and run instructions](../crates/vlean-cuda-worker/README.md) and [acceptance test](../scripts/check-cuda-prover.py).

## Pipeline

1. **Record.** The shared `vlean-record` producer writes the registry of derivations, roots and partitions. The GPU planner checks the digest of the original NDJSON export.
2. **Plan.** `vlean-gpu-plan` chooses contiguous ranges of whole admission units, lowers them into certificates, replays the chosen certificates and writes boundary openings. It builds a tree of Link and Join jobs. A plan starts at the empty root and covers the export. An oversized unit, unsupported input or missing dependency stops the plan.
3. **Generate witnesses.** `vlean-gpu-witness` normalizes IDs, computes digests and creates compact rows and records on the host. A batch produces a matrix of field elements for each active AIR and its public values. Matrix dimensions, AIR indices, lookup multiplicities, rotations and padding are fixed by the circuit.
4. **Prove.** `vlean-cuda-worker` sends the host matrices to the device and generates three kernel tables on CUDA. It runs the OpenVM CUDA prover for K, Link, J0 and J, keeping the key and child commitments resident for each active stage. It checks the kernel pin, planned shapes and public values. Every proof must verify on the host before the worker publishes it to the cache.
5. **Publish.** The GPU planner checks the original export, reconstructs the publication and authenticates the final proof with the local verifier. The CPU CLI can independently check claims against the strict publication.

The CPU CLI, planner, witness generator, circuit definitions, keys and verifier are unchanged from the base branch. Neither GPU binary depends on `vlean-plan` or `vlean-prove` at runtime. The GPU planner's test suite uses `vlean-prove` as an independent witness oracle. The CPU CLI has no CUDA dependency.

## Where the traces come from

| Work | Execution |
| --- | --- |
| Certificate replay, normalization, stores and rules | Host |
| Ordinary kernel tables and generated scope and axiom tables | Host |
| Non-range lookup counting and assignment | Host, parallel with deterministic provider selection |
| Kernel Poseidon2 table | Device, from distinct compression requests |
| Kernel Range16 and Range12 lookups and tables | Device, from the other device matrices and the verifying key |
| Recursive verifier traces for Link, J0 and J | Device, with host preflight |
| Link and Join boundary rows | Host, then uploaded |
| All four proof stages | Device |

The device writes field elements column by column into the matrices consumed by the prover. Each distinct Poseidon2 input takes a 100-byte request. CUDA fills the 301 columns, including padding, and checks claimed outputs for nonzero multiplicities. For the ranges, small programs compiled from the verifying key evaluate the lookup expressions. CUDA accumulates counts and emits the two fixed-height matrices. In normal mode the host skips those requests and matrices. Differential mode builds the reference too and compares every cell.

On the one-batch Init prefix, the device built 524,288 × 301 Poseidon2 cells and 139,264 range cells out of 745,298,484 kernel cells. That is 21.2% by cell count. It measures neither runtime share nor the proportion of recursive traces on CUDA.

## Scheduling

The planner uses actual padded heights and interaction counts for candidate batches. It checks the key's height and interaction constraints, host and device memory estimates and Link capacity. A search can stop near a limit, so the accepted prefix need not be the absolute largest one. Registry partitions are hard boundaries. The host model reserves 2 GiB plus 28 bytes per padded cell. The device model adds a 2 GiB reserve to OpenVM's estimate. Both are heuristics. The planner's transient memory and GPU driver allocations require separate headroom.

A single process owns a device. Host preparation may run ahead only while its estimated reservations fit the host budget. Device work is sequential. A valid cached proof skips preparation. Requests for the same provider are resolved in AIR, row and interaction order. A failure prevents publication of a new proof for that job. Earlier complete proofs remain reusable.

## Single-device measurements

The host had a Ryzen 9 7900, 16 Rayon threads and one RTX 5090 reporting 32,607 MiB of VRAM. Release builds used opt-level 2, x86-64-v3 and CUDA architecture 120. The host and device planning budgets were 46,080 and 29,696 MiB. Times below are individual wall-clock observations. CPU and CUDA comparisons used the same host without concurrent proving jobs. Strict claim verification ran separately on a CPU-only binary built from `57d906b56`.

### Init prefix

The matched plan had 3,450 units and 3,917 declarations. Each worker read the same certificate and boundary, built one kernel proof, one Link and one J0 lift, and checked its proofs. The CPU baseline was a benchmark driver using the original CPU prover on that plan. It bypassed the production CPU scheduler. Both publications had the same root. The independent verifier accepted the axiom-free `Subtype` claim and rejected the wrong address.

| Measured stage | CPU (s) | GPU pipeline (s) |
| --- | ---: | ---: |
| Kernel trace preparation on the host | 15.57 | 6.71 |
| Kernel proving call | 20.94 | 0.70 |
| Complete worker including startup, upload, recursion, checks and I/O | 46.66 | 13.63 |

The worker speedup was 3.42×. A separate fresh run took 14.18 s for planning, 14.45 s for the worker and 2.53 s for publication, or 31.16 s from the registry. Recording the original prefix took 3.96 s separately. Neither run establishes a speedup for the entire CPU CLI.

### Mathlib export prefix

The 10,000-unit prefix contained 10,993 declarations. The first standalone version used sequential preparation. Varying the recording partition size on the same input gave the following results before the compact row and device range changes.

| Partition size | K proofs | Padded K cells | Worker (s) | Peak VRAM (MiB) |
| ---: | ---: | ---: | ---: | ---: |
| 2,048 | 5 | 3.209 billion | 65.25 | 9,696 |
| 4,096 | 3 | 2.924 billion | 66.61 | 17,554 |
| 6,144 | 2 | 2.919 billion | 68.21 | 18,400 |

Larger batches reduced duplicate work and recursion. The smallest proof count did not give the lowest wall time. The largest single K had 1,486,117,392 padded cells. VRAM was sampled every 100 ms, so short peaks may be missed. Different legal layouts can give different roots. Each run was checked against its own publication and the same original export.

After compacting the host rows and moving range evaluation to CUDA, the five-batch plan took 44.94 s with one preparation job and 33.44 s with two. The latter run used 12,040 MiB peak host RSS and 9,728 MiB sampled VRAM. Planning took 48.96 s and publication 5.56 s, giving 87.96 s from the registry. A separate two-batch run with cell-by-cell differential checks enabled passed at 18,400 MiB sampled VRAM. Two logical shards were also exercised sequentially on the same physical GPU, followed by recursion and independent verification.

## Remaining work

- Profile the remaining host lookups by bus. Move the highest-cost expressions and their provider assignment to the device, preserving field arithmetic, row rotations and the exact first eligible provider.
- Expand more AIRs directly from compact row inputs. Compare each new device table cell by cell against the independent CPU witness before removing its host copy.
- Reduce duplicate work between planning and witness generation. The planner currently builds temporary rows to measure candidates. Planning completes before proving begins. A future streaming implementation must preserve the final plan digest, export coverage and proof-cache checks.
- Measure full-library fit and planner memory on a larger disk. A failure on one oversized unit still aborts the plan. No full Init, full Mathlib or physical multi-device result is claimed here.
