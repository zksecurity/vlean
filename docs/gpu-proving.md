# GPU proving from the recorded DAG

See the [build and run instructions](../crates/vlean-cuda-worker/README.md) and [acceptance test](../scripts/check-cuda-prover.py).

## Pipeline

1. **Record.** By default `vlean-record` saves the NDJSON export and its derivation graph in one `.vreg` file. The CPU and GPU provers can both use this file. The GPU planner checks the export digest and the graph checksums.
2. **Plan.** `vlean-gpu-plan` chooses contiguous ranges of whole admission units, numbers each distinct registry row in order, decodes those rows in parallel, writes boundary openings and by default replays the chosen certificates. It builds a tree of Link and Join jobs. A plan starts at the empty root or an authenticated base publication and accounts for every declaration in the export. An oversized unit, unsupported input or missing dependency stops the plan.
3. **Generate witnesses.** `vlean-gpu-witness` normalizes IDs, computes digests and creates compact rows and records on the host. For a streamed run it retains the compact rows of accepted candidates and packs those directly. A batch produces a matrix of field elements for each active AIR and its public values. Matrix dimensions, AIR indices, lookup multiplicities, rotations and padding are fixed by the circuit.
4. **Prove.** `vlean-cuda-worker` uploads packed row inputs, record indices and values, then generates all active kernel matrices on CUDA. It runs the OpenVM CUDA prover for K, Link, J0 and J, keeping the key and child commitments resident for each active stage. It checks the kernel pin, planned shapes and public values. Every proof must verify on the host before the worker publishes it to the cache.
5. **Publish.** The GPU planner checks the original export, reconstructs the publication and authenticates the final proof with the local verifier. The CPU CLI can independently check claims against the strict publication.

The GPU worker targets the same circuit definitions and verification keys as the CPU prover. Neither GPU binary depends on `vlean-plan` or `vlean-prove` at runtime. The GPU planner's test suite uses `vlean-prove` as an independent witness oracle. The CPU CLI has no CUDA dependency.

### Overlap recording and proving

The [concurrent launcher](../scripts/record-and-prove-cuda.py) records with
`--bare` and passes the original export separately. It starts the GPU worker
when it sees the partitioned registry header. With `VLEAN_GPU_FOLLOW=1`,
the streaming planner validates each completed graph and can send its batches
to the device before later graphs exist. The unit count, partition size and
export hash come from the header. Each graph must match that hash and its
expected unit count. The planner checks the outer checksum over the header
and ordered graph digests before writing the seal. A late error can leave
verified kernel proofs for reuse. It cannot authorize publication. Offline
planning continues to require a complete registry.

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

On the one-batch Init prefix the device generated 207 ordinary matrices plus Poseidon2 and both range tables, covering all 745,298,484 kernel cells. A differential run compared all of them against the host. Normalization, hashing the certificate, preparing row inputs, the final ordering of Poseidon2 requests and recursive preflight remain host work.

## Scheduling

The planner uses actual padded heights and interaction counts for candidate batches. It checks the key's height and interaction constraints, host and device memory estimates and Link capacity. A search can stop near a limit, so the accepted prefix need not be the absolute largest one. Registry partitions are hard boundaries. The host model reserves 2 GiB plus 18 bytes per padded cell. Each streaming planner reserves 14 bytes per estimated capacity cell with replay or 12 bytes without replay. The device model uses the larger of OpenVM’s proving estimate and the padded matrices plus temporary witness buffers, with a 2 GiB reserve. The packed row and record buffers are released before the device lookup tables are allocated. The planner and worker share the same rounding rule for lookup slots. Both are heuristics. The planner's transient memory and GPU driver allocations require separate headroom.

In a streamed run the planner hands over one batch at a time and seals the plan only after checking coverage. At most two file flushes are outstanding at a time. A rendezvous limits the number of active witnesses to one. If both estimates do not fit, the planner resumes once the host witness has been uploaded or discarded on a cache hit.

A single process owns a device. Host preparation may run ahead only while its estimated reservations fit the host budget. Device work is sequential. A valid cached proof skips preparation. Requests for the same provider are resolved in AIR, row and interaction order. A failure prevents publication of a new proof for that job. Earlier complete proofs remain reusable.

In a stream, `VLEAN_GPU_FAST_PLAN=1` uses declaration openings from witness preparation in place of certificate replay. It checks the folded commitments against the witness public values. Only the verified proofs authorize publication. The seal covers the plan and can precede completion of the last proof. Offline planning always replays.

With `VLEAN_GPU_DAG_SIZING=1`, the first candidate in a large partition comes from distinct derivations and expressions grouped by AIR. The estimate rounds each group's height up before multiplying by its width. It leaves 10% of capacity for derived tables. The forecast also counts the Link hashes from distinct external imports, exports and the depth of the preceding declaration tree. It can stop before an expensive witness build that would exceed the Link limit. Exact measurement still determines whether the candidate fits. A miss falls back to the ordinary cut search. Changing this option can change the layout and root.

With `VLEAN_GPU_PREFETCH=1`, the planner can start assembling and replaying the next candidate during acceptance. With `VLEAN_GPU_PLAN_JOBS=2` and sufficient host memory it can also size the first candidate of a later partition. It uses that result only if the serial search would try the same range with the same preceding declaration count. All placement, handoff and publication remain ordered. With `--publish` the host resolves declarations during device recursion. Setting `VLEAN_GPU_EARLY_PUBLICATION=1` starts this work alongside kernel proofs, at the cost of holding the export and openings alongside planning. It still authenticates the final proof before writing a publication.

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

### Mathlib preparation measurements

On one RTX PRO 6000 host, the first 14 batches of the full registry covered
164,344,322 rows. Two planning jobs took 210.53 s through the last kernel
verification and four took 100.98 s. Both runs started with empty proof caches
and used the same batch ranges, keys and shapes. The four-job build added the
planning window and raised the host budget from 229,376 to 302,080 MiB.
Recording was running during both measurements. Neither interval includes
recursive proofs or publication.

A separate host test at `94d4ee017` used 20 Rayon threads and the first 2,090
units of partition 10 (zero-based), global units 40,960 through 43,049. It
measured 27,340,519 rule rows. Assembling the certificate took 11.67 s and
measuring it took 16.82 s. Three direct runs took 6.84, 5.91 and 5.85 s.
Each produced the same dimensions and packed inputs as the certificate path.
The reference ran first, so later runs could benefit from cached data. This
test includes changes made after the full proof worker was built.

## Single-device samples

The host had a Ryzen 9 7900, 16 Rayon threads and one RTX 5090 reporting 32,607 MiB of VRAM. Release builds used opt-level 2, x86-64-v3 and CUDA architecture 120. The host and device planning budgets were 46,080 and 29,696 MiB. Times below are individual wall-clock observations. The matched Init prefix comparison used the same host without concurrent proving jobs. Strict claim verification ran separately on a CPU-only binary built from `57d906b56`.

### Full Init

The Lean 4.36 export had SHA-256 `93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`. At `482db442c` the planner covered **58,547 admission units and 59,979 declarations** from an empty accumulator, without exclusions or splitting any unit. Both runs used `--no-certificates` and `MALLOC_ARENA_MAX=16`. The table gives seconds for separately timed commands, excluding compilation, transfers, claim opening and independent verification.

| Stage | 2,048 units per partition | 2,560 units per partition |
| --- | ---: | ---: |
| Record the DAG | 233.83 | 205.38 |
| Plan and prove, including recursion | 325.64 | 332.40 |
| Publish | 22.76 | 22.76 |
| Registry to publication | 348.39 | 355.15 |
| Export to publication | 582.22 | 560.53 |

Recording the first run overlapped a separate Init prefix job. A differential test finished during the first seconds of startup. The second run was isolated. Totals use unrounded timings. The larger partitions reduced padded cells by 9.9% but increased the time from registry to publication by 6.76 s. The recording conditions differed, so the total times do not establish which partition size is faster.

| Measurement | 2,048 | 2,560 |
| --- | ---: | ---: |
| Kernel / Link / J0 / J proofs | 30 / 30 / 15 / 15 | 26 / 26 / 13 / 13 |
| Padded K cells | 38,222,799,326 | 34,432,156,502 |
| Largest K in cells | 1,541,317,452 | 1,535,931,798 |
| Peak host RSS in MiB | 17,030 | 20,543 |
| Peak sampled VRAM in MiB | 18,948 | 18,944 |
| Mean sampled GPU utilization | 9.9% | 9.1% |

The publication roots were `07a2f6cf3dec3dde313f0aef73bae02f4be4a57f0873895f076b0a8704a2e8ca` and `1d37c33d77a84dfa10f77cf340bfdc9f45f220bd5e2dda7e16bd762a1a8941a5`, respectively. For both publications the unmodified CPU verifier accepted `Subtype` with no axioms and the string-decoding proof for unit 48,690 with only `propext` and `Quot.sound`. It rejected a wrong address for each. The axiom-free result applies to the selected claim.

In the isolated run, planning took 312.27 s and overlapped K proving. Candidate replay took 210.88 s, including 72.03 s that the planner waited for replay. Measurement took 140.49 s and assembly took 45.61 s. The K proving calls summed to 25.39 s. Recursion took 17.82 s. These overlapping times do not add up to elapsed time. Host planning and replay limit throughput on this workload.

The best archived CPU run for this export took 1,311.88 s through publication on a 64-core AWS m7a.16xlarge at `58fd7e040`. The isolated single-5090 system finished 2.34× faster. This comparison includes differences in host hardware, recording, batching, scheduling and proving. The matched worker comparison below controls for the host and the plan.

### Full Init from a prebuilt DAG

The 2,048-unit layout above was repeated on the same host with 57,344 MiB of host budget. The device budget stayed at 29,696 MiB. All 30 batch boundaries, certificate hashes, shapes, boundary commitments and the final root matched. Only the budget changed in the serialized plan. Every run started with an empty proof cache.

| Configuration | Planning (s) | DAG through publication (s) | Mean sampled GPU activity |
| --- | ---: | ---: | ---: |
| Original 46,080 MiB host budget | 304.39 | 348.39 | 9.9% |
| Lookahead with 57,344 MiB, `0ad7990a4` | 244.58 | 288.69 | 12.0% |
| Also prepare the publication during recursion, `92913fa3a` | 244.30 | 270.63 | 10.7% |

The two lookahead runs used `VLEAN_GPU_PREFETCH=1` and one planner. The higher host budget allowed planning to overlap every batch. Starting publication during recursion saved another 18.06 s in these runs. The first two measurements sample the GPU during the worker only. The last measurement includes publication in that interval. Both new publications passed the same strict CPU checks, including negative tests. The DAG times exclude recording and independent verification.

### Init prefix

The matched plan had 3,450 units and 3,917 declarations. Each worker read the same certificate and boundary, built one kernel proof, one Link and one J0 lift, and checked its proofs. The CPU baseline was a benchmark driver using the original CPU prover on that plan. It bypassed the production CPU scheduler. Both publications had the same root. The independent verifier accepted the axiom-free `Subtype` claim and rejected the wrong address.

| Measured stage | CPU (s) | CUDA with ordinary host matrices (s) | CUDA with all K matrices on device (s) |
| --- | ---: | ---: | ---: |
| Kernel preparation on the host | 15.57 | 6.71 | 2.20 |
| Kernel proving call | 20.94 | 0.70 | 0.80 |
| Complete worker including startup, upload, recursion, checks and I/O | 46.66 | 13.63 | 9.27 |

The matched worker speedup was 5.03× after parallelizing preparation of stores, hashes and rule rows. Device expansion and lookup assignment took 0.09 and 0.14 s within upload. A separate streamed run took 16.10 s for planning and proving together and 2.54 s for publication, or 18.64 s from the registry. Recording the original prefix took 3.96 s separately. These runs do not establish a speedup for the entire CPU CLI.

### Mathlib export prefix

The 10,000-unit prefix contained 10,993 declarations. The first standalone version used sequential preparation. Varying the recording partition size on the same input gave the following results before the compact row and device range changes.

| Partition size | K proofs | Padded K cells | Worker (s) | Peak VRAM (MiB) |
| ---: | ---: | ---: | ---: | ---: |
| 2,048 | 5 | 3.209 billion | 65.25 | 9,696 |
| 4,096 | 3 | 2.924 billion | 66.61 | 17,554 |
| 6,144 | 2 | 2.919 billion | 68.21 | 18,400 |

Larger batches reduced duplicate work and recursion. The smallest proof count did not give the lowest wall time. The largest single K had 1,486,117,392 padded cells. VRAM was sampled every 100 ms, so short peaks may be missed. Different legal layouts can give different roots. Each run was checked against its own publication and the same original export.

After compacting the host rows and moving range evaluation to CUDA, the five-batch plan took 44.94 s with one preparation job and 33.44 s with two. The latter run used 12,040 MiB peak host RSS and 9,728 MiB sampled VRAM. Planning took 48.96 s and publication 5.56 s, giving 87.96 s from the registry. A separate two-batch run with cell-by-cell differential checks enabled passed at 18,400 MiB sampled VRAM. Two logical shards were also exercised sequentially on the same physical GPU, followed by recursion and independent verification.

With all K matrices generated on CUDA, the five-batch worker took 19.51 s with two host preparation jobs. The two-batch worker took 26.05 s with one. Both the layout and concurrency changed, so the difference cannot be attributed to batch size alone. A streamed five-batch run took 44.25 s for planning and proving together plus 5.54 s for publication, or 49.79 s from the registry. A separate run compared every device witness with the host witness on all five batches. It produced the same root as offline proving of the five-batch plan.

### Large declarations

We checked claims for the actual target declarations against their dependency-closed exports. The Init string-decoding proof, `TensorProduct.AlgebraTensorModule.rTensor_tensor` and `Coalgebra.TensorProduct.assoc._proof_2` used an explicit allowlist of `propext` and `Quot.sound`. `Algebra.TensorProduct.map_ker` additionally required `Classical.choice`. The independent CLI rejected a wrong address for each.

The coalgebra run covered 2,646 declarations, 4.99 billion padded cells and three K proofs. Its largest K contained 1,966,908,094 cells. Peak sampled device memory was 24,988 MiB. The planner and GPU worker together took 106.27 s and publication took 3.11 s. Other small acceptance checks ran on the machine during this test. Assembly and shape measurement across candidate batches consumed 43.28 s and 36.26 s respectively.

### Mathlib with large terms

We combined the first 10,000 units of the Lean 4.36 Mathlib export with six dependency closures, retaining each declaration once. The result had 16,476 declarations in 15,158 units. The registry contained 130,062,883 rule occurrences and 81,892,683 distinct rules across 15 partitions of up to 1,024 units. The two partitions starting at units 10,240 and 11,264 accounted for 16.49 billion of the 23.22 billion padded K cells.

Both runs used the same RTX 5090, binary at `6edfee2e1`, prebuilt registry, 29,696 MiB device budget, 57,344 MiB host budget, 16 Rayon threads, lookahead and concurrent publication. Each produced 23 K, 23 Link and 23 Join proofs from an empty cache. The plans matched byte for byte and the publication root was `0c7f9fe62578306f1789ff4552397c1070acbc3d6bc3a7413b25342843a49c75`. The unmodified CPU verifier accepted eight named targets including `Coalgebra.TensorProduct.assoc._proof_2`, `Algebra.TensorProduct.map_ker` and `AlgebraicGeometry.Spec.sheafedSpaceMap_comp`. The allowlist contained `propext`, `Quot.sound` and `Classical.choice`. An additional incorrect address was rejected.

| Planners | DAG through publication (s) | Planning (s) | Between batches (s) | Peak RSS (MiB) | Sampled GPU activity |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 239.25 | 221.88 | 190.36 | 20,825 | 8.8% |
| 2 | 243.73 | 226.54 | 191.62 | 22,707 | 8.7% |

These are single observations. Both peaked at 25,264 MiB sampled VRAM. The second planner supplied 12 of 14 later partitions. The two it missed were the two largest, which each needed five batches. Keep one planner by default.

#### Why row count alone misses the limit

The planner counts distinct DAG nodes with a bitset and estimates padded cells per node from the last fitting candidate. In the one-planner run, counting took 0.48 s. Preparing compact inputs and measuring table sizes took 118.42 s and replay took 144.90 s. These phases overlap. Five oversized candidates cost 56.77 s of sizing work, including assembly and copying. The final K proving calls summed to 17.09 s.

For example, batches 17 and 12 had 5.45 and 6.27 million distinct nodes respectively. They expanded to 1.22 and 1.91 billion padded cells. Rules have different widths, some rules create multiple rows and admission rows can repeat. Grouped tables sum their member rows before rounding up to a power of two. Scope and axiom tables depend on generated requests, and the Poseidon2 height depends on distinct compression inputs. Lookup scratch space and interaction limits also affect admission.

The subsequent planner change avoids retrying a nearly identical large candidate when the shortest extension of an accepted prefix already exceeds the revised row target. Host regression tests use the observed Init and Mathlib cut sequences. The timings above precede this change.

#### Earlier RTX 5090 projection

The independent recording census at `c18aace18` counted 8,725,622,822 occurrences across 722,128 units and 739,452 declarations. Scaling these two runs by occurrences gives 4.46 and 4.54 hours from a recorded DAG on the same host. This assumes comparable sharing, table mix, planning retries and throughput. It is a projection from one selected workload. Sixteen units in that census exceed eight million occurrences and the largest has 24,772,799. An oversized unit would stop the run.

### One RTX PRO 6000 Blackwell

The measurement starts with an existing registry and the original export. It ends when the worker exits after authentication and saving the publication. It includes process startup, kernel and recursive proofs and host preparation. Recording, transfer and independent CLI verification are outside the interval. Each row is a cold process with an empty proof directory. The PRO host used a 600 W Server Edition card with 97,887 MiB reported by the driver, a Threadripper PRO 9985WX with a quota of 30.7 logical CPUs and 16 Rayon threads.

On the 16,476-declaration sample, the 5090 and PRO hosts ran the same worker with byte-identical plans at the same memory budgets. Total time went from 239.25 to 219.50 s (1.09×), while the kernel proving calls took 17.09 and 18.19 s respectively. The machines have different CPUs. The time difference cannot be attributed to the card alone.

On the PRO host, skipping redundant replay and accelerating normalization brought the same plan to 146.90 s. After adding parallel certificate copying and sizing from per-table counts, the worker took 97.19 s with 23 batches. The number of failed candidates fell from four to zero. This last change altered the cuts. At 84 GiB of device budget with the ordinary row target and tiled launches the run took 95.50 s with 17 batches.

#### Why large batches needed a worker change

The first wide run failed proof verification at 4.04 billion padded cells and produced no publication. The pinned OpenVM backend (`a6b4761`) computes a 32-bit element offset in its 2D interpolation launches. A codeword column with 2^25 entries leaves room for 128 columns in one launch. The worker now dispatches consecutive column slices on the same stream and propagates launch failures. Only the addressing changes. The worker still uses a single proof for the batch, with the original keys, transcript and verifier. Tests check all three launchers against host results with an artificially small slice size. The larger real workload verified a 4,985,590,916-cell batch.

#### More memory versus more planning in parallel

For this test the prefix grew to 32,768 units, retaining the six dependency closures. The export had 39,326 declarations, 36,619 units and 239,949,606 rule occurrences. The registry contained 124,467,415 distinct rules across nine partitions of up to 4,096 units. All runs used a host budget of 109,568 MiB. Compare within each pair to isolate a setting.

| Worker | Device budget | Planners | K proofs | Padded cells (billions) | Peak VRAM (MiB) | DAG through publication (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `9cbb194cd` | 29 GiB | 1 | 25 | 35.25 | 24,873 | 163.76 |
| `9cbb194cd` | 84 GiB | 1 | 11 | 29.68 | 59,971 | 145.11 |
| `93cb0a619` | 60 GiB | 1 | 13 | 33.04 | 51,445 | 148.45 |
| `93cb0a619` | 60 GiB | 2 | 13 | 33.04 | 51,445 | 132.73 |

Increasing the memory budget saved 11.4% of wall time. The number of K, Link and Join proofs combined fell from 76 to 33. In the second pair, two planners reduced the time the worker waited between batches from 83.1 to 59.8 s, with identical plan bytes. The two-planner reservation at 60 GiB was 100,352 MiB including fixed overhead. At 84 GiB this host budget admitted only one planner.

Small runs exaggerate fixed costs. With one K, one Link and one Join, a 500-unit prefix took 5.16 s and a 10,000-unit prefix took 22.36 s. Recursion including its key setup took 2.05 and 2.19 s respectively. The kernel trace grew from 64 million to 2.88 billion cells.

#### Eight new targets

The second sample uses eight separate targets chosen from eight bands of the last 70% of the export. Their dependency closures include 37,738 declarations and 193,420,555 rule occurrences, including the million-rule `Algebra.Generators.CotangentSpace.compEquiv.eq_1`. About 62% of occurrences in the selection census also occur in the first sample. The samples share foundations and neither is a random sample of Mathlib.

At 84 GiB and one planner, the nine-batch run took 117.64 s at `9cbb194cd` and 107.53 s at `d65c8a33d`. The latter included parallel witness preparation and early publication. Time through the K stage was nearly identical at 95.84 and 95.75 s. Starting the export work early removed most of the wait after recursion. Peak process RSS went from 27,284 to 26,392 MiB. Budget for the extra export memory even though these peaks were similar. Both runs used identical plans and produced the same root. The fixed CPU verifier accepted all eight claims and rejected the additional wrong address.

#### Later worker and allocator comparison

At `8ab49d4a4` the 39,326-declaration sample took 121.65 s with two planners, early publication, 60 GiB of device budget and 109,568 MiB of host budget. With jemalloc 5.3.0 preloaded into the same worker it took 116.48 s. The plans and roots matched. The time waiting for certificate destruction fell from 16.9 to 4.7 s, while the time waiting between batches rose from 51.7 to 62.1 s. The 4% net difference warrants more trials before changing the default allocator.

With two planners, early publication, jemalloc and budgets of 76,800 MiB device and 122,880 MiB host, the 37,738-declaration sample took 80.74 s. Time between batches fell to 38.15 s. Its nine batches and root matched the earlier runs, with only the budgets changing in the plan. This comparison combines several changes. It measures the configuration as a whole.

#### Largest unit from the recording census

The largest unit in the earlier census was the private proof ending in `sym2x_add_sub_eq_addSubMap_sym2x._proof_1_8` in Mathlib's elliptic curve development. We isolated its dependency closure, including all literal dependencies. The resulting 10.7 MB export contained 3,135 declarations in 2,753 units. Recording it took 143.8 s separately. The entire closure contained 29,218,671 rule occurrences and 26,872,501 distinct rules.

The run at `d65c8a33d` used one partition, one planner, early publication, 90,000 MiB of device budget and 109,568 MiB of host budget. The whole closure fit in one K proof. Its 4,909,400,348 padded cells reached the key's maximum trace height and used 63.7% of the interaction bound. The planner reserved 76,550 MiB of device memory. The sampled peak was 63,081 MiB. The run took 39.22 s from the registry including 29.26 s of planning, 4.16 s in the K proving call and 2.21 s for recursion. The strict CPU verifier accepted the requested theorem and rejected a wrong address. We repeated the run with a 60 GiB budget. After proving all dependencies in one batch, the planner measured the single target at 24,772,799 rows and 74,455 MiB of estimated device memory. It correctly stopped without publication. The planner refused the unit before uploading it.

At 75 GiB of device budget and 120 GiB of host budget, the later worker at `8ab49d4a4` with jemalloc proved the dependencies and then the entire target in two K proofs. The target alone took 4,661,554,366 padded cells and reached the trace height limit. The complete run took 34.37 s with 60,863 MiB of sampled peak VRAM. This was a single partition, so there was no second partition to plan concurrently. The new layout changed the publication root. The fixed CPU verifier accepted the same theorem and rejected the wrong address. The largest rule count need not produce the widest padded trace.

#### Earlier projections from small PRO samples

A size estimate based on rule occurrences alone overweights repeated foundation code. The two samples above have 124.5 and 89.5 million distinct registry rules in 239.9 and 193.4 million occurrences. Sharing also changes when batches end inside a partition.

We estimated distinct rules in each of 177 partitions of 4,096 units using archived rule fingerprints sampled at 1 in 4,096. The fingerprints come from an older recorder with higher rule counts and two missing units. For each fingerprint in a partition, average the ratios of new to old counts for its contributing units, capping each ratio at 1.2. Sum those weights and multiply by 4,096. This gives about 5.67 billion distinct rows summed across partitions. The weighting was calibrated on the same samples. It does not account for duplication when a partition needs several proofs.

Multiplying measured wall time by 5.67 billion divided by the summed batch row counts gives 1.76 hours from the 39,326-declaration sample, 1.89 hours from the 37,738-declaration sample and 1.81 hours from the 16,476-declaration sample with tiled launches. These runs used one planner with an 84 GiB device budget. They assume comparable table mix, input throughput and cut retries, and that every unit fits. The original 39,326-declaration run at that budget took 145.11 s. With parallel witness preparation and early publication it took 141.56 s, of which 23.71 s were K proving calls. Time through the K stage increased from 122.05 to 129.00 s, partly offsetting the publication gain. These are single runs before the smaller parallel row buffers in `f91297531`. The two larger samples share many dependencies. This extrapolation does not establish a completion time or feasibility for the whole library.

## Published examples

The [Mathlib publication](../examples/mathlib/) and [original compact RH claim](../examples/riemann-hypothesis/)
come from two consecutive runs on 26–27 December 2026 UTC at `f8deaed74`.
Each started from the uncompressed export with an empty proof cache and a fresh
registry. RH used the Mathlib publication from the first run.

The circuit sources and production key pins match
[#75 at `ac2aed39a`](https://github.com/zksecurity/vlean/pull/75).
The nested block rule now exposes the root that commits to both the block
structure and its interfaces. Literal slots must have empty axiom sets.
These changes replace the kernel and Link keys. Both Join keys are unchanged.
Use a verifier built with the new pins for these examples.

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

The host had one RTX PRO 6000 Blackwell Workstation Edition (97,887 MiB, 600 W,
driver 615.71.09), an EPYC 9654 with a quota of 92.16 logical CPUs, and 550 GiB
of NVMe space. The instance rate including storage was $2.058/hour. The two
production clocks cost about $2.30 at that rate, excluding network charges.

The previous key took 2,546.34 s for Mathlib and 1,507.31 s for RH on the
same machine with the same exports and settings. The new total was 0.8%
lower. One measurement per key does not establish a performance change.
Both publication roots stayed the same because the declarations and batch
boundaries were unchanged.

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

## Full Mathlib on one RTX PRO 6000

This earlier baseline predates the shared recording workers and early Links.

The complete Lean 4.36 export included dependencies such as Init and Std.
It contained 739,452 declarations in 722,128 admission units. We started at
the canonical empty declaration tree, with no trusted initial declarations.
The axiom policy allowed `propext`, `Quot.sound` and `Classical.choice`.

| Identifier | SHA-256 or tree digest |
| --- | --- |
| Uncompressed export | `e1b400ff20d16bd0146455dc09a1c984e4c6de7b9507e2a500fcca5f80e4fdfd` |
| Initial tree | `4eb417df5e6350e323b8fc7a1cdbe1f76c4be3d866b5e0a153ca947f2382ad07` |
| Final tree | `0bd7433e2d96cba60262734d711fb71312728c18306291562092b67235f6ceea` |
| Full publication | `a6469db72f64fc917ca4379a7926707142945a53e0c24ba14901a7e10026149d` |

### Baseline on 26 December 2026

One RTX PRO 6000 Blackwell Workstation GPU ran alongside an EPYC 9B14 host
with a CPU quota of 92.16 cores and a 427 GiB memory limit. We used jemalloc,
28 Rayon threads and release builds targeting x86-64-v3. The recorder used
one pool of 48 workers and 4,096 units per partition. The successful worker
used the direct planning window at `eae28386e`, four planning jobs,
90,000 MiB device and 302,080 MiB host budgets, DAG sizing, fast planning,
early publication and follow mode without persisted certificates.

| Wall interval | Elapsed |
| --- | ---: |
| Recording start to publication | 3 h 05 min 55 s |
| Recording alone, including input loading | 8,344.4 s |
| Successful worker start to publication | 9,307.7 s |
| Stream through the last K proof, including planning and waits | 8,417.0 s |
| Recursive aggregation after the K proofs | 871.0 s |

These intervals overlap. Recording began at 09:32:06 UTC. After two stopped
worker attempts and preparation tests, the successful worker started at
10:02:53 with an empty proof cache. Recording ended at 11:51:10 and publication
finished at 12:38:01. The first interval therefore includes 30 min 47 s before
the successful worker started. The recording continued uninterrupted. Export
creation, decompression and independent CPU verification are outside that interval.

The 177 partitions occupied 353,870,679,160 bytes. They contained
8,723,512,270 rule occurrences and 5,667,688,726 distinct derivations summed
over partitions. The 374 K proofs covered 5,834,766,238 rows and
1,564,314,145,338 padded cells. There were 374 Links and 374 Joins, including
lifts. All 1,122 proofs were newly generated and passed their host checks.

The K proving calls took 873.5 s. The consumer waited 7,138.6 s between
batches, including delays for recording and host preparation. Exact sizing
rejected 232 of 606 candidate cuts. This build preceded the Link cost
forecast. Link jobs took 760.7 s, including 576.9 s in the combined trace
phase and 71.6 s proving. Join jobs took 108.4 s.

The independent CPU verifier built from `57d906b56` accepted the publication
against the original export with 17 pinned declaration addresses. The strict
verification command took another 1,074 s. A separate local check accepted
the downloaded claim from the empty tree and rejected a changed address.

### Measuring the changes on a dependency-closed excerpt

The reruns used the same host and GPU. We selected four runs of consecutive
units starting 72%, 80%, 88% and 96% through the export, plus three large
units with 8.5 to 11.3 million rule occurrences each. We included their
dependencies in export order. The largest unit from the full run (24.8
million occurrences) was excluded. The excerpt's uncompressed SHA-256 was
`09f9a166e0a634bbd1b229f5fde1500366909a519031ef83f269d8d2ae52da4e`.

The resulting 33 partitions contained 135,128 units, 143,024 declarations
and 1,299,812,351 rule occurrences. The 44 K batches had 749,284,786 rows,
176,530,336,292 padded cells and 401,238 imports. That covers 14.9% of
the full recording work by occurrences, 12.8% of its K rows and only 6.6%
of its imports. Shared foundations account for most of the excerpt.

Both runs used four planners, a 332,800 MiB worker host budget, 90,000 MiB
on the device and 4,096 units per partition. They included the new Link
limit forecast and parallel Link boundary preparation. Run A used recorder
`b67601593` and worker `dc5ec2b5e`. Run B added parallel import opening
(`b3773e484`) and a shared allowance for live certificates across recorder
pools (`c16eaf4fe`). We also changed the worker and pool counts, so the
difference measures the combined effect. Each configuration ran once.

| Excerpt measurement | A, 8 pools × 8 workers | B, 12 pools × 6 workers |
| --- | ---: | ---: |
| Input loading and recording | 597.1 s | 506.5 s |
| Sum of recorder workers' memory waits | 4,928 worker-s | 296 worker-s |
| Placement, summed over accepted batches | 30.6 s | 3.4 s |
| Start to last K proof | 619.7 s | 527.9 s |
| K proving calls | 117.6 s | 117.3 s |
| Aggregation after the K proofs | 48.8 s | 48.7 s |
| **Start to publication** | **675.5 s** | **583.6 s** |

Recording and proving overlapped. Worker waits are summed across threads
and cannot be subtracted from elapsed time. The end-to-end improvement was
13.6%. Both runs made 44 K, 44 Link and 43 Join proofs from an empty cache,
with zero rejected cuts. The registry SHA-256 matched across runs
(`417771051aec2ef0caa18be6826e00530021ac115f5b8c9bbf1902d42d749711`).
The plans and layouts were byte-identical.
All 286,056 records preceding the final proof matched. The proof bytes
differed. Both publications had final tree
`2a8ff778053431a75e4e344f464b2a366dbac6eb0a64057a6e3412ac283eef7d`.
The fixed CLI strictly verified all four pinned claims against the excerpt
in both runs, taking another 208.0 and 204.3 s respectively.

### Isolating planning and proving

We ran the same B worker with an empty proof directory on the finished
excerpt registry. From DAG to publication took **237.9 s**. The kernel
stream took 181.6 s and aggregation took 48.8 s. The sum of waits between
kernel batches fell from 310.3 s with concurrent recording to 1.3 s with
the registry ready. K proving calls took 117.8 s. Both runs still prepared
the publication on the host. The independent strict check of B was using
one CPU core during most of this test.

The saved-DAG harness required a byte-identical publication after proving.
That comparison failed at byte 71,720,208, in the proof record. The worker
had already authenticated and written the result. Across the two runs of
the B worker, 40 of 44 kernel proof files matched byte for byte and the
remaining four differed. We did not isolate the source of the variation.
The plan, layout and all pre-proof records matched B. The fixed CPU
verifier accepted the new publication against the excerpt and all four
pinned addresses in 202.6 s.

To check the forecast where imports are expensive, we also read partitions
172 through 175 (zero-based) of the original full registry. We used the
actual number of preceding declarations for each partition. On the baseline
these four partitions had 12 accepted batches and 16 rejected cuts. With
the new forecast, all 12 first choices passed exact sizing, covering
129,561,688 rows and 231,816 imports. Eight used over 99% of the Link
limit. Opening and forecasting the four extracted graphs sequentially
took 19.0 s. Four concurrent jobs then built the compact witnesses and
checked their sizes in 20.1 s. This CPU test excludes extracting the
graphs, tree placement and proving.

### What the excerpt predicts

Scaling B's 583.6 s by the full-to-excerpt ratio of rule occurrences (6.71)
gives 65.3 minutes. Using K rows instead (7.79) gives 75.7 minutes.
These are two extrapolations through publication on one GPU. They exclude
the independent strict verification pass. The last partition contains all
three giant terms, so simple scaling repeats a long final wait. In the other
direction, only one of 44 excerpt batches was limited by Link cost, compared
with 99 of 374 in the original full run. Neither calculation demonstrates
sub-hour completion.

Scaling the separate saved-DAG measurement by K rows gives about 31
minutes from an existing registry. It assumes the same data supply rate
and comparable work per row. With recording included, multiplying the
GPU count alone leaves a substantial host bottleneck. This measurement used one device. The later streaming coordinator can
distribute K and Link proofs while the same plan is being built.

## Original compact RH extension

This earlier run used the baseline Mathlib publication.

The Lean 4.36 export of the original compact proof (archived as
`grh-lean` revision `13a36bd`) has uncompressed SHA-256
`996e46b55258783d3691610b4c8443ece55dcd38d71be3cad7a7cc701946d7dc`.
The digest matched the sealed plan. This run used the original Lean bodies
and optimized recording and proving software. Of the 209,316 declaration
identities in the export, 170,410 matched the authenticated Mathlib base.
The extension added 38,906 declarations in 38,397 units.

On one RTX PRO 6000, recording started at 13:40:26 UTC on 26 December.
Publication of the extension took about 4,087 seconds from that start,
including recovery from a recorder stall. The run reused 22 checked K
proofs from an earlier attempt with the same input. It covered 217 K proofs,
217 Links and 218 Joins. Links took 131.3 seconds after the kernel stream.
The comparison with the archived challenge finished at 14:49:52, **1 h
09 min 26 s** from recording start, excluding the existing Mathlib proof,
machine setup and an earlier sizing probe.

The aggregated claim passed the fixed CPU verifier from the canonical empty
root with no trusted publications. The allowed axioms were `propext`,
`Classical.choice` and `Quot.sound`. The coverage audit matched every
declaration in the compact export. A strict comparison of the entire
Mathlib layout with that smaller export would also require declarations
absent from the export. We checked the standalone claim and the archived
challenge, and rejected a wrong address.

## Sharing CPU workers and running Links between K proofs

These later tests used one RTX 5090 on an EPYC 9655 host with a 46.08 CPU
quota and 103.7 GiB of RAM. We returned to the 15,158-unit large-term
Mathlib excerpt above. Its SHA-256 was
`d5f69415ab72ada40033246dff01fe156b7ff04972d31edec3bbdb27de12874e`.
At 2,048 units per partition, it had eight partitions, 79,743,054 distinct
rules summed across partitions and 17 K batches. One partition accounted
for 78.9 million of 130.1 million rule occurrences.

Both runs used 24 recording workers, four pools, jemalloc, 20 Rayon threads,
two planning jobs, 29,696 MiB device and 65,536 MiB host budgets. We used
the direct GPU path with follow mode, DAG sizing, fast planning, early
publication and no saved certificates. We started with empty proof caches.
The reference used the earlier RH worker and the recorder with the
stuck-projection change. The updated binaries included the recorder's
allocator and expression cache changes, indexed shape lookup, shared workers
and early Links. The scheduling options are off by default.

| Measured interval | Reference | Updated |
| --- | ---: | ---: |
| Recording start through publication | 131.86 s | 96.02 s |
| Time waiting between K proofs in that run | 93.74 s | 56.64 s |
| Separate run from a saved DAG through publication | 38.30 s | 34.85 s |

The updated worker with early Links disabled took 36.50 s from the same
saved DAG. With early Links enabled, 13 of 17 Links ran between K proofs.
All 13 were checked again at the normal aggregation step. Each configuration
ran once. The registries and plans matched byte for byte. The independent
CPU verifier accepted eight addresses from the empty root with strict
publication checks and rejected a wrong address. Verification ran outside
the timed intervals.

The combined run used 1,029 CPU seconds, up from 964. The largest individual
process peaked at 26.4 GiB RSS, up from 20.4 GiB. These are per-process
peaks and exclude simultaneous use by the other process. Leave host memory
for the recorder, and measure on the intended partition distribution.
The 27% wall-time reduction on this uneven input does not establish a
full-library or multi-GPU speedup.

We also isolated worker sharing on a different set of eight dependency
closures (35,645 units, 193,420,555 occurrences). We used the same updated
recorder binary for both runs with 24 workers, six pools and the 192-unit
partition size of the RH extension. Across 186 partitions, fixed pools took
84.82 s and shared workers took 77.74 s, including input loading. Registry
bytes matched. CPU time rose from 1,034 to 1,195 seconds. This test covered
recording alone. Sharing is useful when workers would otherwise wait on a
slow partition, and can cost throughput when other processes need the CPU.

## Scaling the Mathlib excerpt across physical GPUs

We repeated the 143,024-declaration excerpt above on a single dual-socket
EPYC 9554 host with four 96 GB RTX PRO 6000 Blackwell Server Edition GPUs
and driver 610.57.04. The container had a quota of 122.88 CPUs and
1,026 GiB of RAM. GPUs 0 and 1 were on one NUMA node, GPUs 2 and 3 on
the other. We used the first N cards. We did not isolate NUMA effects.

Every timed publication used fresh proof directories. The runs used
the same checked registry, except that the two recording runs each built
it from scratch. The plans and layouts compared byte for byte. All 44
first cuts fit. We used four planning jobs, direct lowering, DAG sizing,
prefetch, fast planning, follow mode, early publication, streamed Links
and jemalloc. The budgets were 90,000 MiB per device and 471,040 MiB
for the host. Rayon had 36 threads in the planner and 8 in each device
process. Times include authentication and writing the publication.
Independent strict CLI verification is separate.

All 14 publications shared the same root. Their 286,056 records before
the proof matched byte for byte. The proof bytes can differ. The fixed
CPU verifier checked each publication against the export and accepted
all four pinned addresses from the empty root under the three allowed
Lean axioms. It rejected the all-zero address for every compact claim.

### From the saved DAG

The ordinary worker sends its own inputs to one GPU. With
`VLEAN_GPU_DEVICES=N`, a coordinator assigns work dynamically. Its child
processes each handle a K proof and its Link, then request the next
batch. The coordinator verifies the cached Links against the sealed
plan and proves Joins on the first card. Using one child measures the
cost of this arrangement. The ordinary worker is the faster one-GPU
baseline. It proves Links during gaps or at the end.

| Path | K stream including any early Links | Remaining recursion | Through publication |
| --- | ---: | ---: | ---: |
| Ordinary, one GPU | 209.2 s | 41.4 s | 258.1 s |
| One child | 316.0 s | 15.6 s | 336.8 s |
| Two children | 209.6 s | 16.0 s | 230.8 s |
| Four children | 242.4 s | 15.7 s | 263.6 s |

The coordinator sent 83.12 GiB of packed data per run. Sending took a
summed 74–78 seconds across dispatch threads. With the default CUDA
allocator settings, the median K proving time per billion cells for
batches of at least four billion cells grew from 0.58 s on the ordinary
worker to 3.41 s with four children. The planner spent 185.6 s in the
handoff to the four workers, including waiting for a worker or memory.

### Where GPU time went

A separate instrumented build retained all 44 sets of packed inputs
in RAM. It scheduled the largest batches first and used fresh K and Link
directories for each device count. Preparing the inputs took 74.3 s.
The times below start once the device workers are ready and include
transfers, verification, writing K and Link proofs and worker shutdown.
They exclude preparation, Joins and publication. Only the last set of
proofs went through aggregation. Five single-threaded CPU verification
jobs ran during preparation and part of the two-device test.

| Workers | K and Link wall time | Speedup | Sum of cuMemSetAccess and cuMemUnmap times |
| ---: | ---: | ---: | ---: |
| 1 | 264.6 s | 1.00× | 39.4 s |
| 2 | 151.2 s | 1.75× | 53.4 s |
| 4 | 128.1 s | 2.07× | 220.9 s |

The last column measures host time in the two driver calls, summed
over workers. These calls can include waits. They do not measure
exclusive device execution time. Input order and allocator reuse also
differ from streaming in export order.

### Larger allocator pages and retained openings

Setting the backend's `VPMM_PAGE_SIZE=33554432` before startup changes
the virtual memory pool to 32 MiB pages. This also moves allocations
smaller than 32 MiB to the CUDA stream allocator. With four children,
the median K proving time per billion cells for large batches fell from
3.41 s to 0.59 s. The sum of K proving times fell from 718 s to 107 s.
The entire stream took 88.8 s, but the publication thread took 152.0 s
to read its inventory, parse the export and resolve openings. Much of
its work ran concurrently with the stream and Joins.

Repeating the prepared-input test with four workers and larger pages
reduced K and Link time after worker setup from 128.1 s to 58.4 s
(130.5 s to 60.6 s including setup). Summed host time in
`cuMemSetAccess` and `cuMemUnmap` fell from 220.9 s to 3.0 s.
Summed time in `cudaMemcpyAsync` stayed close to 111 s. The second
test also retained openings, but had finished that work before the
timed phase. An independent CPU verification overlapped part of it.

With `VLEAN_GPU_EARLY_PUBLICATION=1 VLEAN_GPU_IMPORT_OPENINGS=1`, the
publisher keeps the two hash inputs computed for each declaration
during its inventory pass. It checks them against both expected digests
and matches the openings to the sealed layout. It can skip the second
export parse. The ordinary offline publisher and the strict verifier
remain independent checks.

| Saved DAG to publication | Ordinary, one GPU | Two GPUs | Four GPUs |
| --- | ---: | ---: | ---: |
| 32 MiB pages | 222.6 s | 155.6 s | 159.2 s |
| Plus retained openings | 214.9 s | 159.5 s | 111.5 s |
| Speedup within that row | 1.00× | 1.35× | 1.93× |

On four cards the publication inventory and rehashing together took
8.0 s. The K and Link stream finished in 90.6 s, followed by 15.4 s
of recursion and 5.4 s of final publication work. The one- and two-card
paths could already hide most of the opening work. These single runs
cannot establish the significance of a few seconds of difference.

The planner spent 50.8 s waiting on speculative preparation in the
four-device stream and 19.6 s on handoffs, compared with 4.2 s and
112.8 s on two devices. The first figure is time in the planner's
window wait, not GPU idle time. These measurements point to faster
host preparation, transfers and the single-device Join tail as the
next scaling targets.

Larger pages affect allocation rounding and the balance between
allocators. For example, sampled device memory peaked at 74,368 MiB
on two GPUs with larger pages versus 71,997 MiB at the default. The
setting is a benchmark option with a memory trade-off. Check the
backend's required allocation granularity and leave headroom on each GPU.

### Recording included

The original allocator settings with 80 shared recording workers and
12 partition pools took 349.6 s on the ordinary single GPU path and
347.8 s on four GPUs. The recorders finished in 301.4 s and 287.2 s
respectively, plus about 11 s each for input loading. The last partition
contains all three giant terms. The single GPU used gaps for 41 of the
44 Links. The number of cards made little difference to total time.

These are individual measurements on one machine. CPU quota, placement,
allocator behavior, available GPU memory and the mix of large terms
can all change the results. Some trials overlapped independent
verification jobs using at most five CPU cores. The tuned runs used an
existing DAG. They do not measure an optimized full-library run or
establish a sub-hour time including recording.

## Remaining work

- Reduce repeated decoding and assembly when testing neighboring cuts. Profile planner memory on whole libraries.
- Improve the forecast for generated tables, especially jumps in the padded Poseidon2 height. Keep exact checks on the selected batch.
- A single oversized unit still aborts planning. All units fit in this Mathlib export. The compact RH extension also fit at the budgets used for its successful run.
