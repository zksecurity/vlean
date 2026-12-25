# GPU proving from the derivation graph

The [offline worker](../crates/vlean-cuda-worker/README.md) proves the K batches of a finished plan on one CUDA device. It keeps the K key resident and verifies each proof before writing it. The original CPU CLI at `57d906b56` resumed these proofs, built Link and Join and verified the resulting publications against the export. The worker takes certificates produced by the registry planner. It does not read raw graph rows.

| Stage | Implemented | Target after profiling |
| --- | --- | --- |
| Graph selection, packing and certificate replay | CPU | CPU |
| K (kernel) trace | CPU matrices uploaded per AIR | GPU expansion from compact inputs |
| Link and Join trace | CPU | GPU recursive verifier with CPU boundary rows |
| SWIRL proving | GPU for K, CPU for recursion | GPU for K, Link, J0 and J |
| Claim verification | CPU | CPU |

## Measured batch sizes and publication

Prefer the largest whole-unit batches that fit. On 3,450 Init units we kept the export and registry fixed and changed both planning ceilings. The larger plan reached one K per registry partition, six batches of 512 units and one of 378. Going further requires recording larger partitions. All K jobs ran serially on one RTX 5090 (32,607 MiB, 500 W) with a Ryzen 9 7900 and 16 Rayon threads. The worker used CUDA 13.3 and `CUDA_ARCH=120`.

| Same Init input | Default | Larger batches |
| --- | ---: | ---: |
| Row ceiling | 250,000 | 2,000,000 |
| Host budget per K | 10,240 MiB | 28,672 MiB |
| K / Link / Join jobs | 24 / 24 / 23 | 7 / 7 / 7 |
| Import entries | 9,204 | 3,899 |
| Rule rows | 3,793,762 | 3,418,070 |
| Padded cells | 1,146,624,966 | 954,479,666 |
| CPU trace | 13.67 s | 13.85 s |
| Upload | 0.65 s | 0.55 s |
| GPU prove | 4.59 s | 1.90 s |
| Total K worker | 21.90 s | 18.89 s |
| Peak VRAM sampled every 100 ms | 2,293 MiB | 3,683 MiB |
| CPU resume through publication | 419.75 s | 123.04 s |

The K timings are single isolated runs with fresh outputs, including key setup, certificate reads and self-verification. They exclude CUDA process startup, recording, planning, network transfer and CPU publication. Publication used one CPU job at a time on a separate host, with nine threads for the default plan and seven for the larger plan. Host load varied. Treat the publication times as observations. The change in proof count is reproducible without a GPU.

Both plans covered the same ordered units without exclusions or skips. Each had its own root. The CPU CLI reused every staged K proof with unchanged hashes, accepted the `Subtype` claim under strict publication and no axioms, and rejected the wrong address. PhaseA, NestedAdmission and two layouts of 700 Init units passed the same checks. For the 700 units, one K eliminated 180 imports and used 64.56M padded cells versus 77.96M in two K proofs. Median worker times across three fresh runs were 1.97 s and 2.17 s respectively.

For a 10,000-unit Mathlib prefix the default plan produced 77 K proofs. All passed separate CPU verification including both planned public roots. The K worker took 74.84 s, including 47.65 s building CPU traces, 2.34 s uploading and 14.51 s proving on device. This run stopped before Link and Join.

The CPU trace path now counts frequent single-value range lookups in arrays, with a hash-map fallback. Trace construction still dominates K time. The larger gain in the publication run came from avoiding recursive jobs. Prioritize GPU Link and Join and profile CPU trace preparation alongside that work. Keep the existing planner checks while measuring a GPU-specific memory budget.

## What the first experiment changed

The same host ran both backends with 16 Rayon threads on a Threadripper PRO 7975WX and one RTX 5090 (32,607 MiB, 425 W power limit, driver 610.57.04). Builds used Rust 1.100.0, release optimization level 2, `x86-64-v3`, CUDA 13.3.0 and `CUDA_ARCH=89,120`. This is a portable CPU baseline. Recheck with native CPU tuning before projecting production cost.

| One K per input | Padded cells | Interaction slots | CPU trace | CPU prove | GPU upload + prove | Proving speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| PhaseA, 10 units | 0.26 M | 0.10 M | 4 ms | 1,764 ms | 113 ms | 15.6× |
| InitSelected, 7 | 0.62 M | 0.20 M | 11 ms | 1,792 ms | 146 ms | 12.3× |
| NestedAdmission, 41 | 27.55 M | 51.53 M | 307 ms | 4,179 ms | 254 ms | 16.5× |
| Init, 700 | 64.56 M | 13.72 M | 1,241 ms | 2,877 ms | 243 ms | 11.9× |
| Init, 1,200 | 186.76 M | 41.40 M | 3,563 ms | 6,417 ms | 401 ms | 16.0× |
| Init, 2,000 | 384.34 M | 89.20 M | 9,710 ms | 11,233 ms | 651 ms | 17.2× |

Each input used a fixed prefix of a single-partition registry, with zero imports. The harness called `lower::assemble`, reference replay, shape measurement and CPU trace generation once per case per run. It checked the measured cell count and preserved original AIR indices. The two largest batches exceed the default CPU planning budget. No production packing, cut, recursive proof or claim verification ran here.

Times are medians of three CPU trials and six GPU trials per case (three for the largest two), including the first trial. Each GPU trial uploaded fresh matrices, synchronized, proved with a reused device key and synchronized again. CPU timing includes the normal `prove_owned` key transport and excludes the harness's matrix clone. The speedup excludes startup, host key generation, device key setup, trace building and verification. The trace column is a single measurement from the GPU run. See the [per-case measurements](reports/gpu-proving/5090.csv).

For 2,000 units, assembly took 3.69 s, replay 2.71 s, shape measurement including a certificate clone 7.57 s and trace construction 9.71 s. Median upload was 71 ms, proving 581 ms and CPU checking 70 ms. Adding just trace and proving gives roughly 20.94 s on CPU and 10.36 s with CUDA using the same trace time. Planner work can be shared or cached, so measure an actual publication separately.

### Implementation order

1. **Integrate K and measure a full publication.** Keep CPU verification, the job memory scope and device admission. Start with one GPU. Memory sampling at 100 ms reached 5,652 MiB during the large run and can miss short peaks. A 32 GB card sufficed for these inputs. Size future jobs using both cells and interactions. NestedAdmission had fewer cells and more interaction slots than Init 700 and took longer to prove.
2. **Measure key reuse early.** The K host key took 302 ms to generate, GPU engine creation 31 ms and K transport 236 ms. Transport alone cost about as much as the entire upload and proof at 700 units. Independently transporting Link, J0 and J succeeded in 125, 80 and 76 ms respectively. Test concurrent residency and actual recursive proofs next. Compare the scoped worker with the persistent design in section 5 before scaling.
3. **Start the CPU work in section 3 alongside recursion.** In a separate 2,000-unit trace profile, lookup collection took 3.01 s, assignment and residual filtering 1.28 s, witness and certificate destruction 1.89 s, preparation 2.67 s, main row expansion 0.35 s and generated tables including ranges and Poseidon 0.33 s. At 700 units, median lookup collection and assignment were 305 and 183 ms versus 46 ms for expansion. Profile allocation and map merging, try compact exact lookup keys and dense witness storage, and measure repeated preparation across planning and proving. Preserve the CPU reference and compare every cell.
4. **Choose device trace work from the new profile.** If lookups still dominate, prototype GPU counting and provider assignment on the same fixtures, including transfer costs. Porting only main row expansion would address about 4% of the large trace. Defer additional GPUs until CPU preparation and recursive work can keep one device busy.

## Where the graph ends

Keep the [recording format](../crates/vlean-dag/README.md), AIRs, proof parameters, verification keys, wire format and verifier unchanged. The graph supplies derivations. The meaning of an import and the local number of a store entry or rank can depend on which units go into K. For example, when a declaration and its consumer share K, the consumer can cite its local admission rank. In a separate K it cites an import with rank zero. A recorded row alone cannot decide which witness to emit.

1. Use the existing NDJSON plus `--registry` workflow. Bind the input digest, whole-library checksum, selected units and plan to the run. The original export still supplies the expected declarations and interfaces. GPU workers should only need checked job data and matching keys. A standalone file-only claim interface is separate work.
2. Keep [packing](../crates/vlean-plan/src/select/packing.rs) and [lowering](../crates/vlean-plan/src/select/lower.rs) on the CPU. One partition can yield many K jobs. Keep complete units, all roots and cyclic groups in ordinary selections. Scope each 64-bit graph ID by partition and table. Use node identity, including premise providers, for sharing. Preserve per-interval structural instances, child-first dense store remapping, private slots, rank rebasing and premise rewrites. Match external names by digest and the complete imported interface. Reuse existing cut, piece and rearrangement handling for oversized units.
3. Preserve certificate replay, export checks, width and reference-only rule rejection, planned shape, interaction and stacking limits, proof checks and strict publication verification. Checksums only detect corruption. Keep unchecked packed bytes away from GPU indexing. If reading packed tables later, validate offsets, lengths, widths, zero-stride counts, bounds, groups and all conversions before launching kernels.

## 0. Freeze a CPU reference and measure where time goes

Create both fixture layouts. Run from the repository root with a fresh output directory.

```sh
cargo build --release --locked -p vlean-record --bin vlean-record --example replay
out=$(mktemp -d)
for name in PhaseA InitSelected; do
    for size in all 2; do
        file="$out/$name-$size.vreg"
        target/release/vlean-record "tests/lean/$name.ndjson" "$file" 2 --partition-size "$size"
        target/release/examples/replay "$file" 1048576
    done
done
```

For a reproducible worker test, use all units of each small partition as one K input. Run `lower::assemble`, reference check, `measure_shape_owned` and `traces_owned`. Compare the three measured totals with `cut::kernel_shape`. This is a fixed fixture selection independent of the planner's packing heuristic.

| CPU reference at this revision | Rules after assembly | Active AIRs | Padded cells | Interaction slots |
| --- | ---: | ---: | ---: | ---: |
| PhaseA, all 10 units together | 109 | 74 | 256,242 | 98,192 |
| PhaseA, final two units in a size-2 partition | 24 | 46 | 167,924 | 86,160 |
| InitSelected, all 7 units together | 1,391 | 108 | 621,018 | 200,320 |

The CPU probe matched all 11 shapes across these four recordings. These figures check the trace input only.

The [partition test](../crates/vlean-plan/src/select/packing/tests.rs#L489-L531) on the integration base `57d906b56` compares the complete inventory with the plain planner. Repeat this for CPU and CUDA publication runs, including the reasons for any exclusions.

Bring the probe timers into the [job timings](../crates/vlean-plan/src/timing.rs). Separate graph read, assembly, replay, certificate I/O, shape measurement, key generation, key transport, normalization, hashes, stores, rules and boundaries, expansion, lookup collection, assignment, teardown, upload, proving and verification. Use the existing `prepare` callback. Record nested subphases separately to avoid double counting. Keep a fixed corpus of small, median, high-percentile, expression-heavy and cut-piece jobs and a CPU run with the original plan.

## 1. One K with CPU traces

### Start with the existing plan and resume path

The first production interface is a separate offline batch worker. A local test with the unmodified `57d906b56` CPU binary accepted a saved PhaseA CUDA proof, created Link and Join, and verified the complete publication for `polyId` with no axioms. The K file hash stayed identical and the job reported `created: false`. A wrong address was rejected.

1. Record each registry afresh and use the exact same CPU executable, export, registry, work directory and budget for both `vlean plan` and `vlean prove`. The binding includes the executable digest. Keep the CPU planner and publication on a systemd host with the existing cgroup limits. A CUDA container can run the middle step with a bounded copy of the checked plan, jobs and certificates.
2. Lock the run, validate the stored plan and job identifiers, and preflight certificate availability. Reuse the kernel checks and atomic output path. Initialize one device per process and transport the host K key once. Require the K pre-hash to match the [production pins](../crates/vlean-join/tests/join/tests/production_key_pins.json). Skip valid outputs. Fail on missing or invalid required input, a CUDA error or a proof that fails CPU verification. Keep the planning and coverage policy unchanged.
3. For an external host, bring back only the expected regular proof files with bounded sizes. Never replace local descriptors or certificates from the remote host. Record hashes before resuming on CPU. Require every expected GPU proof to be reused, reject any rebuild and compare hashes after publication. Verify the claim with the base CPU binary using the original export and strict publication checks. Compare inventory and root against the plan.
4. Assign existing proof keys to workers with `--shard I/N` and give each device a private staging directory. Four logical shards covered the 24 Init keys exactly once in sequential tests on one GPU. Physical multi-GPU scheduling and automatic collection remain untested. Bound preparation by host memory.

### Later scheduler integration

Keep this optional until benchmarks show that separate planning and proving are a material cost. Give the scheduler an independent device resource, reserve it for transport through proof, and bound the number of live CUDA contexts separately. A device error, pre-attachment crash or failed proof verification should abort the run. Only explicitly diagnosed host witness failures may lead to declaration isolation. A staged kernel worker must still emit the memory promotion event and wait for the scope grant before proving.

### Process boundary

Build a separate `vlean-cuda-worker` crate with the optional [openvm-cuda-backend at v2.1.0](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-backend/src/engine.rs) in its own Cargo invocation. Use a binary target with `required-features = ["cuda"]` and optional CUDA dependencies. Leave the worker out of default builds. Ensure workspace CI with `--all-targets` works without CUDA. Check the CPU dependency tree and binary for CUDA libraries, including `cudart`. Recursion feature unification can change the CPU implementation too.

The [pinned allocator constructor](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-common/src/memory_manager/mod.rs#L39-L43) creates a [pool that selects a device](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-common/src/memory_manager/vm_pool.rs#L164-L169) before Rust `main`. That matters for CPU-only hosts and for the [planner's fork workers](../crates/vlean-plan/src/select/fork_workers.rs#L442).

- Keep the CPU supervisor, certificate worker and verifier free of CUDA linkage. Add execution choices `cpu` (default), `cuda-k` (K only) and later `cuda` (all proving) to `vlean prove`. Use `VLEAN_JOBS=1` for correctness runs. Match concurrency for timing comparisons. For a one-shot correctness run, hold an exclusive device lease through key setup and proving. Retain the run lock, parent-death handling and exit reporting.
- [Worker attachment](../crates/vlean-plan/src/pipeline.rs#L980-L999) checks that the parent and child executables have the same inode. Start the regular `vlean worker` as today, including the supervisor's re-exec. Only the authenticated final worker, after [the supervisor branch](../crates/vlean-cli/src/main.rs#L254-L267) and before starting other threads, should exec a matching sibling GPU binary inside the scope. Set `CUDA_VISIBLE_DEVICES` **before exec**. Carry the expected parent and lock through exec, recheck parent, scope and job on entry, and keep planner stages out of the GPU binary. Handle missing devices, startup abort and timeouts explicitly. Never silently fall back.
- Share the [worker entry point](../crates/vlean-plan/src/pipeline.rs#L651), job checks and output handling. Pass the stage, descriptor ID, run location, index and memory grant. The K worker reads the cached, replayed certificate locally. It never opens the graph. No expanded matrices cross the process boundary. Check matching build and job schema versions. Record actual backend, device and proof reuse per job.
- Use a distinct device failure status for CUDA errors, out-of-memory, worker crashes and invalid GPU output. The [scheduler](../crates/vlean-plan/src/pipeline/scheduler.rs#L1429-L1461) can interpret `KernelFailure` as a declaration to isolate under `--partial`. A device failure must never exclude a declaration. Test this by killing a worker and retrying the same job. Preserve the separate certificate repair path.

### Key compatibility before proving

- Continue with a single 32 GB RTX 5090 and `CUDA_ARCH=120` for the worker. Measure peak VRAM across the complete publication. Record the runtime driver, toolkit, GPU, VRAM and build revision. Check the CPU-only build without a CUDA install, then build the worker separately and update the lockfile. Ensure CPU CI does not select CUDA features.
- Try each of K, Link, J0 and J independently before assuming the keys fit together. [GPU key transport](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-backend/src/pkey.rs#L95-L118) expands every AIR, even absent ones. Check the [packed index and monomial bounds](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-backend/src/monomial.rs) before narrowing. Check the [rule codec](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-backend/src/logup_zerocheck/rules/codec.rs#L29-L118) on the host. Per AIR, require columns below 2^16, part indices below 256, offsets below 16 and intermediate indices below 2^20. The codec masks the last of these. Use a conservative upper bound or fail closed when a bound cannot be established. Log expansion counts, time, peak host RAM, resident and peak device bytes. A failing recursion key need not block the first K test.
- Exercise the upstream mixture fixture with cached columns and rotations. As a diagnostic, mirror [the deterministic CPU fixture](../crates/vlean-prove/src/lib.rs#L37-L79) with grinding disabled only for that fixture. All real proofs use the existing production parameters.

### Future in-scheduler acceptance test

Proposed acceptance command on the GPU host after implementation, using the recordings above. The new `--prover` option selects execution and does not change statement identity. The regular CPU planner and the CUDA worker are built separately.

```sh
cargo build --release --locked -p vlean-cli
CUDA_ARCH=120 cargo build --release --locked -p vlean-cuda-worker --features cuda
VLEAN_JOBS=1 target/release/vlean prove tests/lean/PhaseA.ndjson \
    --registry "$out/PhaseA-2.vreg" --work-dir "$out/k-run" \
    --prover cuda-k -o "$out/phase.vlean"
```

This runs K on CUDA and the rest of the publication on CPU. Keep the CPU tool and GPU worker on the same revision. For cross-host builds, override the repository's `target-cpu=native` with a CPU target supported by the deployment host.

- Add a CUDA session alongside [kernel proving](../crates/vlean-prove/src/kernel/proving.rs) and dispatch at the [pipeline K prove call](../crates/vlean-plan/src/pipeline.rs#L515). Keep keygen and `kernel_traces` unchanged. Use `BabyBearPoseidon2GpuEngine` with the exact key parameters. Transport the host proving key, enumerate active traces retaining original AIR indices and public values, call [transport_matrix_h2d_row](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-backend/src/data_transporter.rs#L112-L138) on each, build `ProvingContext<GpuBackend>` and call `prove`. Each proof gets a fresh transcript. Consume host matrices as they upload. The helper allocates temporary storage, transposes and synchronizes per AIR.
- Start with PhaseA recorded as one graph and in partitions of two units. Use fresh proof directories. Compare public values to the CPU trace and planned import/export roots, check the CPU verifier accepts GPU output and exercise normal serialization and resume. Proof byte equality is unnecessary. Require a real GPU invocation and a failure on wrong public roots. Then time ordinary, expression-heavy, near-limit and cut-piece cases separately.

Add a replay mode to the isolated worker now. Time the first proof from process launch, then repeat at least five times within one process with the same key and fresh proof inputs and transcripts. Include upload and verify each output. Use warm service time for the throughput estimate and report cold end-to-end time separately. This isolates the cost of persistence before changing the scheduler.

### Fit a batch on one GPU

1. Extend shape measurement to retain per-AIR dimensions. The current [KernelShape](../crates/vlean-plan/src/cut.rs#L59-L78) only has totals. Use [proving_memory_config().estimate](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/stark-backend/src/memory_metering.rs) in the GPU worker with padded cells split by rotation, interaction slots and constraint evaluation costs. Export a versioned profile containing the [per-AIR round-zero buffer sizes](https://github.com/openvm-org/stark-backend/blob/v2.1.0/crates/cuda-backend/src/gpu_backend.rs#L53-L56), memory coefficients and resident costs. The CPU planner can combine these values with candidate heights. Key the profile by VK pre-hash, prover configuration, build, GPU model and usable VRAM. Bind its digest to any plan whose packing used it. Recheck actual dimensions and available memory before upload.
2. Model the maximum across upload, trace generation and proving, including resident keys, cached commitments, temporary transpose, witness scratch, allocator headroom and prover workspace at each stage. Compare with measured peaks on one device. Use a separate CPU allocation estimate for host preparation, calibrated from RSS. Keep the existing hard host limits and the staged memory grant until measured.
3. Sweep `--rows` and `--memory-mib` within available host RAM, holding the partition size fixed. Keep interaction, stacking, integer and admission checks. Repack smaller or use the existing cut path before freezing the plan. Report unfit jobs explicitly. A CUDA allocation failure during execution should leave a resumable plan.

## 2. GPU recursion and a complete publication

- Keep K on the narrow `cuda` feature. Put `openvm-recursion-circuit/cuda` behind a separate `cuda-recursion` feature because it changes CPU trace generation. Run CPU jobs in the CPU binary. Check all four child pre-hashes and cached commitments against the production pins. Use OpenVM's [CUDA VerifierTraceGen](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/system/mod.rs#L1337-L1506) for the verifier subcircuit. Its preflight still includes CPU work.
- Build VLean's [Link boundary](../crates/vlean-prove/src/link.rs), [Join tree](../crates/vlean-prove/src/join.rs) and continuations `verifier` and `unset` rows on CPU first. Use [cpu_proving_ctx_to_gpu](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/circuits/primitives/src/hybrid_chip.rs#L45-L60) only for rows without cached mains. Pass the external Poseidon, range and power requests into the generator. Check the build without the broader continuations CUDA feature. Preserve child verification before indexing, optional AIR indices, profiles and shape guards.
- Keep GPU commitments in the prover. Leave `vlean-link` and `vlean-join` unchanged. The [CPU context](../third_party/openvm-cpu-backend/src/pcs_data.rs) holds `CpuStackedPcsData` while the GPU transporter accepts `StackedPcsData`. Rebuild cached child-key commitments via GPU `commit_child_vk` for the matching parent parameters. Compare both the child VK pre-hash and commitment to CPU pins before reuse. Cache by parent circuit and parameters plus actual child key. [The recursive J key](../crates/vlean-join/src/lib.rs#L280-L314) can verify either J0 or J.

Exercise two K jobs through two Links and J0, then enough jobs for recursive J, a unary lift and a cut requiring rearrangement. Route pipeline, early joins, previews, publication and rearrangement calls through the same backend selection. Test mixed CPU/GPU children and an all-CUDA proving run. Strictly verify claims against the original export with unchanged axiom and coverage policies.

## 3. Prepare compact witness data on CPU

This work can begin alongside the GPU experiments. Keep the existing builder as an independent reference.

- Split [preparation and expansion](../crates/vlean-prove/src/kernel/witness.rs#L1505-L1644). Introduce a private per-job `PreparedK` with numeric input columns by spec, record arrays indexed by bus and local ID, group spans, metadata for generated tables, public values and measured heights. Keep normalization, hashing and boundary construction on CPU initially. Preserve the CPU order of digest rows by recording it when [iterating the hash store](../crates/vlean-prove/src/kernel/witness.rs#L356). Avoid reordering rows independently on device.
- Respect [normalization](../crates/vlean-prove/src/kernel/normalize.rs). Expression IDs are `4 * seq + tag`. Index by sequence and check the tag. Validate computed IDs before reading. Missing records read as zero. A padding lookup of ID zero may read a real record. Preserve the reserved empty axiom set.
- Reproduce CPU matrices from the dense representation and measure again. Shape estimation evaluates a subset of buses. Never use that shortcut in place of full lookup evaluation. If repeated preparation dominates, cache only accepted jobs with a byte cap, binding to the checked certificate, circuit version and key. Measure persistence cost across worker boundaries before enabling this.

## 4. Generate K traces on device

### First device trace experiment

Use the isolated K benchmark to test the following steps before scheduler integration. Keep the CPU implementation intact as an oracle. Reuse the same uploaded matrices and device key throughout a trial. The proposed modes differ in who fills the matrices handed to the prover.

1. **Upload baseline.** Keep the existing CPU trace builder and time upload, proof and verification separately. Add per-bus counts of requests, distinct messages and message widths, plus per-AIR evaluation and merge times. Use Init 700, Init 2,000 and NestedAdmission. Save a small fixture with the exact ordered rows before multiplicity assignment and the expected final tables.
2. **Probe the device layout.** Upload both CPU-built range tables in column-major order, substitute those device buffers and compare every cell. Upstream GPU interaction evaluation combines messages with challenges and does not expose a raw lookup evaluator. Budget a separate implementation and proceed only after the CPU profile and recursion work justify it.
3. **Generate two complete AIRs.** Generate the [range tables](../crates/vlean-prove/src/kernel/witness.rs#L1457-L1471) directly in OpenVM device memory. For each active lookup on `Bus::Range` or `Bus::Range12`, evaluate the count and message using the verifying key on the uploaded source rows, including generated rows. Reject an out-of-range active index. Check that request expressions do not depend on provider multiplicities. Accumulate field counts in 65,536 or 4,096 bins respectively. If using integer atomics, prove an upper bound on the sum per bin before reducing modulo the field. For height H, write field element i at offset i and its count at H + i. Use the backend's BabyBear representation. Replace the two CPU tables in the proving context, preserving AIR indices. During testing, also download both tables and compare all 139,264 cells. Keep the CPU results for all other buses. The CPU reference still performs duplicate work in this mode.
4. **Move one expensive bus.** Pick the largest measured lookup cost with a fixed message width and no generated-table dependency. Build request and provider tuples on device, reduce by exact message, then scatter to the first eligible provider. Compare CPU and GPU per-key counts, provider positions and residuals. Remove that bus from CPU counting and assignment for the timed run. Measure the complete path including scratch memory and synchronization. Extend to dependent buses in the order below, transferring only the distinct requests needed for any remaining CPU-generated rows.
5. **Replace the source matrices.** Upload dense inputs and record arrays from section 3. Generate one large source AIR from its column descriptions, then extend coverage by measured cost. Use the device matrices directly for lookup counting and proving. Free temporary data as soon as the last consumer finishes. Keep public values tied to the checked job.

For every mode, require identical active AIR indices, dimensions, public values and final cells on fixtures, plus CPU verification of the serialized proof. Exercise imports, padding, duplicate providers, absent tables and bad indices. Compare median elapsed time from a checked certificate to a CPU-verified proof over at least five warmed trials, and report setup separately. Exclude diagnostic downloads and duplicate CPU oracle work from throughput measurements. Keep a faster path only if it improves that elapsed time or demonstrably lowers peak memory.

### Full device pipeline

As a provisional engineering target, prioritize device expansion if expansion, lookup work and transfers together account for at least 15% of warm wall time on the critical path of a representative Init run after dense CPU preparation, or if host memory limits batch size. If normalization and hashing dominate, optimize those first. They remain CPU costs even with device expansion.

| Pass | Work and checks |
| --- | --- |
| Expand | Generate device descriptors from the existing [column descriptions and group layouts](../crates/vlean-prove/src/kernel/eval.rs). Write column-major BabyBear device matrices directly. Cover record reads, canonical integer operations, next-row fields, selectors and group products. Single-table padding evaluates empty inputs with last-row semantics. Group padding is zero. |
| Count | Evaluate [symbolic interactions from the verifying key](../crates/vlean-prove/src/kernel/interactions.rs) with the correct first, last and wraparound rows. Sort and reduce exact bus and message tuples in bounded chunks. Sum in the field. Merge across chunks before generating dependent tables. |
| Generate | Derive abstraction-scope and axiom-union rows from canonically ordered requests. Count their contributions once, then do the same for axiom-subset. Build the two range tables. Generate Poseidon2 from sorted distinct 16-limb compression inputs with existing padding and two extra columns. |
| Assign | Evaluate provider gates and messages with multiplicity columns zeroed. For each exact key, select the minimum eligible (AIR, row, interaction index), then write its count. Reject any nonzero residual. |
| Prove | Feed device contexts into the same GPU prover as milestone 1. Download full traces only in differential tests. |

Start with one high-cost table according to the large-job measurements. In the small InitSelected reference `expression-2` and Poseidon2 account for 169,984 and 154,112 cells respectively. A range table is a simpler first layout test. For a mixed CPU/GPU run, use compact counts and provider positions to reconcile global multiplicities. Keep the CPU implementation of every remaining table. Measure intermediate transfer size. The [pinned Poseidon2 Rust CUDA wrapper](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/circuits/poseidon2-air/src/lib.rs#L31-L32) is test-only, so budget for a production binding.

Compare every active AIR, height, cell, public value, multiplicity and missing-message result against CPU for fixed inputs. Exercise shared premises, nested admissions, partition imports, absent tables, padding boundaries and malformed input. Only replace certificate materialization with direct selected-table gathers if profiling justifies it and the checked replay contract is preserved.

## 5. Keep GPUs busy

Before testing more devices, target at least 50% measured duty cycle on one GPU over a representative run. Scale independent jobs with one exclusive slot per GPU. Use the existing scheduler's ready dependencies. Allow one proof in flight per GPU and stage CPU preparation by available bytes. Measure queue starvation, child waits, device idle time and time from last K to verified root.

The offline worker already amortizes K key setup across batches. For scheduler integration, benchmark a persistent prover in its own memory scope per GPU, caching keys and commitments under a byte cap. Keep preparation in individual CPU scopes. Hand off a bounded read-only buffer of matrices or `PreparedK` via a file descriptor, charge it until acknowledged and validate lengths and job identity. A worker crash invalidates its in-flight request. Release leases, restart and retry from the checked input. Keep CPU verification and atomic proof publication in the job scope. Test interruption and resume, including when a queued buffer's producer dies.

## Measurements and release criteria

Record cold startup and warm throughput separately. Use synchronized device timings, fresh proof outputs and multiple repetitions. Measure end-to-end wall time independently. Report verified admissions per second, coverage, proof counts by stage and peak host/device bytes. Separate recording time from existing-registry runs.

1. Compare the best CPU plan on CPU with that same plan on GPU. Compare GPU runs with host and device K traces separately.
2. Benchmark the best GPU-sized plan on GPU. Include Link and Join overhead. Compare different packings by covered declarations, interfaces, exclusions and assumptions, verifying each plan against its own roots.
3. Run small fixtures, a representative Init slice, full Init, then Mathlib and RH slices. Benchmark one, two and four devices on the same host before scaling to full libraries. Sweep proof budgets separately from recording partition size.
