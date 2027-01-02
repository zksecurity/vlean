# GPU proving from the recorded DAG

See the [build and run instructions](../crates/vlean-cuda-worker/README.md) and [acceptance test](../scripts/check-cuda-prover.py).

## Pipeline

1. **Record.** The shared `vlean-record` producer writes the registry of derivations, roots and partitions. The GPU planner checks the digest of the original NDJSON export.
2. **Plan.** `vlean-gpu-plan` chooses contiguous ranges of whole admission units, numbers each distinct registry row in order, decodes those rows in parallel, writes boundary openings and by default replays the chosen certificates. It builds a tree of Link and Join jobs. A plan starts at the empty root or an authenticated base publication and accounts for every declaration in the export. An oversized unit, unsupported input or missing dependency stops the plan.
3. **Generate witnesses.** `vlean-gpu-witness` normalizes IDs, computes digests and creates compact rows and records on the host. For a streamed run it retains the compact rows of accepted candidates and packs those directly. A batch produces a matrix of field elements for each active AIR and its public values. Matrix dimensions, AIR indices, lookup multiplicities, rotations and padding are fixed by the circuit.
4. **Prove.** `vlean-cuda-worker` uploads packed row inputs, record indices and values, then generates all active kernel matrices on CUDA. It runs the OpenVM CUDA prover for K, Link, J0 and J, keeping the key and child commitments resident for each active stage. It checks the kernel pin, planned shapes and public values. Every proof must verify on the host before the worker publishes it to the cache.
5. **Publish.** The GPU planner checks the original export, reconstructs the publication and authenticates the final proof with the local verifier. The CPU CLI can independently check claims against the strict publication.

## Where the traces come from

| Work | Execution |
| --- | --- |
| Optional certificate replay, normalization, stores and rules | Host |
| Scope, union and subset messages that determine row counts | Host |
| Ordinary K matrices including the scope and axiom tables | Device |
| Non-range lookup counting and assignment | Device, with deterministic provider selection |
| Kernel Poseidon2 table | Device, from distinct compression requests |
| Kernel Range16 and Range12 lookups and tables | Device, from the other device matrices and the verifying key |
| Recursive verifier traces for Link, J0 and J | Device, with host preflight |
| Link and Join boundary rows | Host, then uploaded |
| All four proof stages | Device |

The device writes field elements column by column into the matrices consumed by the prover. Each distinct Poseidon2 input takes a 100-byte request. CUDA fills the 301 columns, including padding, and checks claimed outputs for nonzero multiplicities. For the ranges, small programs compiled from the verifying key evaluate the lookup expressions. CUDA accumulates counts and emits the two fixed-height matrices. In normal mode the host skips those requests and matrices. Differential mode builds the reference too and compares every cell.

For ordinary matrices, programs derived from the circuit and verifying key expand each row and evaluate lookup messages. CUDA accumulates counts and assigns each to the first eligible provider in AIR, row and interaction order. The device message table uses a fingerprint and a separate weighted checksum. Detected collisions trigger a retry with a different seed. This matching is probabilistic. A bad witness must still pass the original verifier. A missing provider can fail generation even if the missing counts would cancel.

### Direct planning from a partition

With `VLEAN_GPU_DIRECT=1 VLEAN_GPU_FAST_PLAN=1` and `--no-certificates`, the
streaming worker builds compact inputs from the checked partition. It numbers
shared objects and rule rows, decodes stores, and writes ordinary rule inputs
directly. It keeps the rules needed for contextual operations, such as
inductive interfaces. Direct mode keys proofs by the partition checksum and
unit interval. A cache hit still requires both planned roots and successful
proof verification.

With three or four planning jobs the planner predicts consecutive cuts within
and across checked partitions. A worker can start the next candidate as soon
as it knows the predicted end of the current one. The planner checks the exact
dimensions and the cost of the boundary against the preceding declarations
in order. If a cut changes, it discards later candidates that depended on it.
Only accepted batches reach the GPU.

## Published examples

The [Mathlib publication](../examples/mathlib/) and [original compact RH claim](../examples/riemann-hypothesis/)
come from two consecutive runs on 26–27 December 2026 UTC at `f8deaed74`.
Each started from the uncompressed export with an empty proof cache and a fresh
registry. RH used the Mathlib publication from the first run.

| Run | New declarations | Partitions | K proofs | Links proved during K | Recording through publication |
| --- | ---: | ---: | ---: | ---: | ---: |
| Empty tree to full Mathlib, including Init and Std | 739,452 | 177 | 368 | 256 | 2,529.04 s |
| Mathlib to original compact RH | 38,906 | 200 | 217 | 214 | 1,492.11 s |

The two clocks total **1 h 07 min 01 s**.
Each starts with the uncompressed export and includes import, recording, overlapping
planning and proving, recursive aggregation, self-checks and publication. Provisioning,
transfer, decompression, opening claims and independent verification are separate.
After transfer, a local CPU aggregation joined the two publications in 37.11 s so
the compact RH claim can be checked from the empty root.

The host had one RTX PRO 6000 Blackwell Workstation Edition (97,887 MiB, 600 W),
an EPYC 9654 with a quota of 92.16 logical CPUs and 550 GiB of NVMe space.

Both runs used 72 shared recording workers, four planning jobs, 28 Rayon threads,
jemalloc and 32 MiB CUDA allocation pages.
The Mathlib run used 12 recording pools, 4,096 units per partition and device/host
budgets of 90,000/332,800 MiB. The RH run used 16 pools, 192 selected units per
partition and 97,700/345,088 MiB. Both used the streaming launcher with
`--no-certificates`, direct DAG lowering, DAG sizing, fast planning, prefetch,
early Link proving, retained import openings and early publication preparation.

The CPU CLI at `f8deaed74` accepted 17 Mathlib addresses from the empty root
with strict publication checking against the export. This took 943.63 s and ran
alongside RH recording. An independent build of the CLI from `ac2aed39a`
accepted the same 17 addresses and the standalone RH claim.
Of the original compact export's 209,316 declarations,
170,410 matched the new Mathlib tree. The remaining 38,906 were checked against
the extension. The aggregated claim passed the archived RH challenge comparator
from the empty root. Both checks allowed only `propext`, `Quot.sound` and
`Classical.choice`. Wrong-address controls failed as expected.
