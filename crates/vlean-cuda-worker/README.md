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

For a fresh run, the following command combines planning, recursive proving and publication. The positional budgets are device MiB and host MiB, in that order. Open and verify the resulting file with the CPU CLI as above.

```sh
CUDA_VISIBLE_DEVICES=0 target/release/vlean-cuda-worker "$out/streamed" \
    --stream "$out/input.vreg" "$input" 29696 46080 --publish "$out/streamed.vlean"
```

The optional final argument `--publish OUTPUT` resolves declaration openings on a host thread while the device proves the recursive tree. The final proof must pass authentication before the file is written. Allow enough host memory to read the export alongside recursion. Omit this option to run `vlean-gpu-plan publish` separately.

Set `VLEAN_GPU_EARLY_PUBLICATION=1` with `--stream ... --publish` to read the export and resolve openings while the planner and kernel prover run. This option defaults to zero and has no effect without a streamed publication. The parsed export and openings need additional host memory outside the planning budget. The worker matches them to the sealed layout and checks the export digest before publishing. The `early_publication` event separates export work, time waiting for the seal and final assembly. An `early_publication_failed` event reports a preparation failure immediately. Proving can still finish and leave reusable proofs, but the worker exits unsuccessfully.

Set `VLEAN_GPU_IMPORT_OPENINGS=1` alongside early publication to retain
the address and interface hash inputs during the publication inventory
pass. The publisher rehashes each pair and matches both digests before
using it. This skips a second export parse and declaration traversal on
that thread. The planner still reads the inventory independently.
The extra inputs use host memory outside the planning budget. The
`early_publication` event reports `import_openings: true`, with collection
included in `inventory_seconds` and rehashing in `opening_seconds`.
The default and offline publication paths still resolve openings with
the verifier's export reader.

The planner hands over the certificate and the packed inputs it built for sizing. When the current witness and the next planning reservation fit the host budget together, planning and proving overlap. Otherwise planning resumes when the worker releases the host inputs after upload, or when it reuses a saved proof. The `stream_admission` events show both estimates in MiB. This mode has one witness in flight regardless of `VLEAN_GPU_PREPARE_JOBS`. The output directory must be new. After the planner seals it with `plan.sha256`, the ordinary `--recursive` command can resume from disk. If the run failed before sealing, start in a new directory and insert `--reuse "$out/streamed"` before `--publish` in the new stream command to import matching K proofs. Even an unsealed directory can supply proofs. The worker checks their public roots and verifies each proof before reuse. No publication can be produced from an unsealed plan.

For runs limited by scratch space, place `--no-certificates` before `--reuse` and `--publish`. The planner hashes the certificates and saves only boundaries, proofs and plan metadata. Publication and reuse of complete proofs work as usual. Recover a missing or damaged kernel proof by streaming the original registry again into a new directory with `--reuse OLD_DIR`. Offline repair needs saved certificates.

### Extend an existing publication

Set `VLEAN_GPU_INITIAL` to a complete publication proved from the empty root.
The planner authenticates it, reconstructs the tree and checks each import
against the current root. The base must contain its leaves directly, without
references to other bases. `vlean-gpu-plan prepare` turns a publication with
other layers below it into such a base, and writes the units to record. A declaration counts as covered only if its address,
information digest and axiom set match. Extra declarations in the base are allowed.

Record the original export with `--units FILE`, giving the increasing zero-based
indices of all units still to prove. Each unit must be wholly covered or wholly
new. A completed registry gets a name and count check before proving. When
following a growing registry, a missing declaration may surface only at sealing.

This example extends a one-axiom base with the rest of the PhaseA fixture.
It uses the binaries and fresh output directory from the build example.

```sh
head -n 4 "$input" > "$out/base.ndjson"
seq 1 9 > "$out/units"
target/release/vlean-record "$out/base.ndjson" "$out/base.vreg" 1
target/release/vlean-cuda-worker "$out/base" --stream "$out/base.vreg" \
    "$out/base.ndjson" 29696 46080 --publish "$out/base.vlean"
target/release/vlean-record "$input" "$out/rest.vreg" 3 --partition-size 2 --units "$out/units"
VLEAN_GPU_INITIAL="$out/base.vlean" target/release/vlean-cuda-worker "$out/rest" \
    --stream "$out/rest.vreg" "$input" 29696 46080 --publish "$out/rest.vlean"
"$v" aggregate "$out/base.vlean" "$out/rest.vlean" -o "$out/combined.vlean"
"$v" open "$out/combined.vlean" throughLet --base "$out/base.vlean" -o "$out/combined.vclaim"
"$v" verify "$out/combined.vclaim" --address "$("$v" hash throughLet --export "$input")" \
    --allow-axiom "$("$v" hash baseP --export "$input")" \
    --strict-publication "$out/combined.vlean" --base "$out/base.vlean" --export "$input"
```

The extension alone is conditional on the base root. Aggregation proves the
combined root from the empty tree. Keep the base file for resolving its layout.
A strict audit of the combined publication needs an export covering every
base leaf as well as the new declarations.

### Prove while recording

For an export with several partitions, the first kernel proof can start while
the recorder is writing later partitions. The following example uses a fresh
directory, a 96 GB RTX PRO 6000 and a host with over 400 GiB of RAM.

```sh
out=$(mktemp -d)
CUDA_VISIBLE_DEVICES=0 RAYON_NUM_THREADS=28 VLEAN_RECORD_PROGRESS=1 \
  VLEAN_GPU_FAST_PLAN=1 VLEAN_GPU_DAG_SIZING=1 VLEAN_GPU_PREFETCH=1 \
  VLEAN_GPU_DIRECT=1 VLEAN_GPU_PLAN_JOBS=4 VLEAN_GPU_EARLY_PUBLICATION=1 \
  python3 scripts/record-and-prove-cuda.py Mathlib.ndjson "$out/mathlib.vreg" \
    "$out/work" "$out/Mathlib.vlean" --workers 48 --partition-size 4096 \
    --device-mib 90000 --host-mib 302080 --no-certificates
```

Budget separately for the recorder, the export and the worker. Use local disk
for the entire registry, scratch files and proof cache. The launcher waits for
the file header, then sets `VLEAN_GPU_FOLLOW=1` for the streaming worker. For a
single graph it waits for recording to finish and runs the ordinary worker.

On the 92-core, 427 GiB test host, the faster Mathlib excerpt run used
`VLEAN_RECORD_PARTITION_JOBS=12`, `--workers 72` and `--host-mib 332800`
with the other settings above. That divides the recorder into 12 pools of
six workers. The pools share a limit on live certificate rows and can stage
up to 24 partitions before the writer catches up. Budget for those temporary
files in addition to the registry. See the [measurements](../../docs/gpu-proving.md#measuring-the-changes-on-a-dependency-closed-excerpt)
for the workload and the limits of extrapolating from it.

To attach to an existing recording, set `VLEAN_GPU_FOLLOW=1` on a
`--stream` command once the recorder has created its partitioned file. Keep the
export and completed partitions unchanged. Each graph must pass its checksum
before the planner uses it. The final library digest and complete coverage are
required before sealing the plan. A recorder that stops writing can leave a
standalone worker waiting up to 30 minutes for the next partition. The launcher
detects recorder failure and stops the worker. Use `--reuse` to recover matching
proofs after a failed stream.

### Direct witnesses for large libraries

Use `VLEAN_GPU_DIRECT=1` with `VLEAN_GPU_FAST_PLAN=1`, `--stream` and
`--no-certificates` to build compact inputs straight from the checked DAG.
The host still prepares stores, digests and contextual rules. The device
expands the tables and assigns multiplicities. For a small differential test,
set `VLEAN_CHECK_DEVICE_TRACE=1` to build a separate host reference as well.
Leave that variable unset for performance runs.

Direct mode supports `VLEAN_GPU_PLAN_JOBS=3` or `4` in addition to the usual
one or two. With three or four planners, work can proceed on several batches
within one partition. The planner accepts them in order and discards guesses
after a changed cut. The device still proves one kernel at a time. Check
`planning_jobs` in the `input` event for the number the host budget admits.
The `window` events report which candidates were available ahead of time
and which were used.

Each direct cache key binds the partition digest and the unit interval.
To reuse these proofs, keep the same registry, direct mode, budgets and
sizing settings. A stream that hashes serialized certificates uses different
keys. Both modes check the proof and its public roots on every cache hit.

### Faster planning for a recorded DAG

To try the streaming optimizations on a 32 GB card, start with a fresh directory and enough host memory for the following budgets.

```sh
VLEAN_GPU_FAST_PLAN=1 VLEAN_GPU_DAG_SIZING=1 VLEAN_GPU_PREFETCH=1 \
  CUDA_VISIBLE_DEVICES=0 target/release/vlean-cuda-worker "$out/fast" \
    --stream "$out/input.vreg" "$input" 29696 57344 \
    --no-certificates --publish "$out/fast.vlean"
```

- `VLEAN_GPU_FAST_PLAN=1` derives the import and export openings from the packed witness and checks their commitments against the public values. It skips host certificate replay only in a stream. The worker verifies every new or reused kernel proof against both planned roots. Publication still requires authentication. The planner records this choice in `no-replay.txt`. A seal means planning finished, even if a proof later fails. To get row-level diagnostics, repeat in a new directory with `VLEAN_GPU_FAST_PLAN=0 VLEAN_GPU_DIRECT=0 VLEAN_GPU_PLAN_JOBS=1`, the same registry, budgets and sizing option. Offline planning always replays.
- `VLEAN_GPU_DAG_SIZING=1` counts distinct rule nodes and expressions by table, including expression arity and power-of-two padding. For the first candidate in large partitions it combines those estimates with the exact Link hash count. The latter can shorten a cut with many imports before witness generation. The `cut` event gives `predicted_cells` for these candidates. Every candidate still goes through exact measurement. Generated tables and interaction bounds can force a smaller cut. The default row target applies on small partitions and when the scan exceeds its scratch budget. This setting can change cuts, cache keys and the publication root.
- Both switches default to zero. Set them independently. The `input` event records the effective planning mode and whether DAG sizing was requested.

Set `VLEAN_GPU_PREFETCH=1` on the planner or streaming worker to start assembling one candidate while the preceding batch is being accepted. With enough host memory the planner also starts the candidate's replay early. This requires the full planning reservation to fit alongside each of the current and previous batches. The planner skips lookahead if memory is tight or an abandoned replay is still running. Lookahead preserves the batch order and the plan checksum. The `prefetch_wait` entry in the plan's `phase_seconds` records time waiting for this work. Assembly can overlap the previous batch, so summing the batch and cut timings overstates elapsed time.

To try planning two independent partitions at once, set `VLEAN_GPU_PLAN_JOBS=2`. The default is one. For example, on a host with sufficient RAM, use

```sh
VLEAN_GPU_PLAN_JOBS=2 VLEAN_GPU_PREFETCH=1 CUDA_VISIBLE_DEVICES=0 \
  target/release/vlean-cuda-worker "$out/parallel" \
  --stream "$out/input.vreg" "$input" 29696 57344 --no-certificates \
  --publish "$out/parallel.vlean"
```

Check `second_lane` in the `input` event. With replay, the current key and 29,696 MiB of device budget, the second planner needs at least 56,406 MiB of total host budget. The minimum changes with the device budget and replay mode. Read `second_lane_host_mib` from the same event when two planners are requested. Smaller budgets use one planner. The second planner can only help when the registry has multiple partitions. It can measure the next partition’s first DAG forecast in advance. Without a forecast, it tries the whole partition and checks that serial planning would choose that range. The `lane` events report which guesses were used. A partition requiring many batches may see little overlap. The planner still admits and commits batches in order. Use the same host and device budgets when comparing one and two planners.

### One RTX PRO 6000 Blackwell

For very large declarations, start with one planner and enough room for wide batches. The following settings fit the entire dependency closure of the largest unit in our Mathlib recording census. Set `input` to the Lean export. Use a fresh directory and leave host memory for the export, allocator and operating system beyond the 107 GiB budget. The [measurements](../../docs/gpu-proving.md) include all proof stages and publication.

```sh
out=$(mktemp -d)
target/release/vlean-record "$input" "$out/input.vreg" 20 --partition-size 4096
RAYON_NUM_THREADS=16 MALLOC_ARENA_MAX=16 CUDA_VISIBLE_DEVICES=0 \
  VLEAN_GPU_FAST_PLAN=1 VLEAN_GPU_DAG_SIZING=1 VLEAN_GPU_PREFETCH=1 \
  VLEAN_GPU_PLAN_JOBS=1 VLEAN_GPU_EARLY_PUBLICATION=1 \
  target/release/vlean-cuda-worker "$out/pro" \
    --stream "$out/input.vreg" "$input" 90000 109568 \
    --no-certificates --publish "$out/pro.vlean"
```

For a registry with many partitions and additional host RAM, try `VLEAN_GPU_PLAN_JOBS=2` and replace the two budgets with `76800 122880`. This combination admitted two planners on the eight-target sample and also proved the largest recorded unit after its dependencies. The measured runs used jemalloc 5.3.0 via `LD_PRELOAD`. The worker does not require it. A 61,440 MiB device budget handled the 39,326-declaration sample but refused the largest unit even on its own. If a single unit cannot fit, planning stops. Keep headroom beyond the largest observed requirement when choosing budgets for new inputs.

Large matrices require a linker supporting GNU `--wrap`. This worker splits the pinned backend's interpolation launches into column ranges so that the offset in each launch fits in 32 bits. The proof still commits to the entire matrix. The worker does not split a declaration across kernel proofs.

## Size and schedule batches

Choose a registry partition size large enough for sharing. A batch stays within one partition and contains whole units. For a small export use `all`. For larger ones, start with 2,048 or 4,096 units per partition and measure. The planner tries large contiguous prefixes and shrinks them as needed. Its fit tests cover padded trace sizes, interaction bounds, the Link boundary and separate host and device estimates. Budget values are MiB. They include reserves for fixed costs. They are estimates and do not enforce an operating system memory limit. Planning can transiently hold several certificates. Leave additional headroom.

The offline worker defaults to one witness at a time. To overlap host work for adjacent batches, set `VLEAN_GPU_PREPARE_JOBS=2` on the worker. The sum of their estimated host reservations must fit the plan's host budget. Device proofs still execute sequentially, with one resident key per active proof stage. Large batches can consume the whole reservation. Compare wall times on the same plan, because durations of concurrent jobs overlap.

The current planner requires an empty base and complete coverage. It stops on unsupported input or a single unit that exceeds the budget. It does not divide units, drop declarations, or retry on CPU. Registry boundaries and different legal batch layouts can change the publication root.

## Check and resume

The worker holds the plan lock, verifies each proof on the host and uses atomic file replacement. A rerun verifies and reuses valid proofs. It preserves rejected bytes as `*.invalid.N` and rebuilds that job. File errors, failed device work or bad new proofs stop the run. To move a job between hosts, keep a private copy of the complete plan directory. Certificates and boundaries contain witness data. The publisher checks the export digest, reconstructs the layout and authenticates the final proof.

```sh
CUDA_VISIBLE_DEVICES=0 python3 scripts/check-cuda-prover.py --check-traces --check-repair
CUDA_VISIBLE_DEVICES=0 python3 scripts/check-cuda-prover.py --stream --early-publication --check-traces --check-repair
CUDA_VISIBLE_DEVICES=0 python3 scripts/check-cuda-prover.py --stream --no-certificates --check-traces
CUDA_ARCH=120 cargo test --release --locked -p vlean-cuda-worker --features cuda-recursion
CUDA_ARCH=120 cargo clippy --release --locked -p vlean-cuda-worker \
    --features cuda-recursion --all-targets -- -D warnings
cargo test --release --locked -p vlean-gpu-witness -p vlean-gpu-plan
```

With `--stream`, the script compares the streamed and standalone publications byte for byte. Add `--early-publication` to check that the worker resolved all openings during proving. The script uses four PhaseA batches, checks every proof's reuse and hash, optionally damages one cache entry, then verifies a claim and tests a wrong address. Use `--cli` to point at a previously built verifier. The default worker expands every active K matrix on CUDA. `VLEAN_CHECK_DEVICE_TRACE=1` compares the cells, public values and Poseidon2 requests with an additional host witness. Leave it unset for timing. To diagnose a device mismatch, `VLEAN_GPU_EXPAND=0` builds ordinary tables on the host while keeping Poseidon2, range tables and proving on the GPU. There is no automatic fallback.

The worker emits JSON lines. `kernel_witness` measures host stages. `lookup_slots` reports the number of slots and bytes requested for each device lookup table, with a seed for each attempt. `device_witness` measures expansion and lookup assignment within upload. `poseidon_trace` and `range_trace` are part of upload. `cuda_kernel` and `cuda_recursion` report device allocations. Driver and pool reservations can raise the sampled VRAM peak. `cuda_run` covers the offline kernel stage, `cuda_stream` covers the combined planner and kernel stage and `cuda_recursion_run` covers recursion. Time the entire process to include CUDA startup.

For Link jobs, `phase_seconds.boundary_trace` times the host construction of
the statement, declaration paths and lookup requests. Independent paths are
hashed in parallel and merged in import order. The `trace` phase includes
recursive verifier trace generation, host preflight, uploads and device
synchronization. Add both fields when comparing with earlier workers that
included the boundary in `trace`. The `prove` phase starts after synchronization.

Use `stream_proofs` to see whether the GPU worker is waiting on the planner. It reports the time to the first batch, the sum of waits between batches, the longest such gap and the final wait for the seal. These are elapsed times on the receiving thread, excluding time spent on early Links. Sample GPU activity separately to distinguish device work from host preparation and verification. For a streamed run with `--publish`, time the whole command from a prebuilt registry to include publication.

In a single-device stream, set `VLEAN_GPU_STREAM_LINKS=1` to use gaps between kernel
batches for Link proofs. The worker checks for a ready kernel before each
Link. A kernel that arrives during a Link waits until it finishes. The
worker verifies and caches each early proof, then checks it again against
the sealed plan before using it. Joins and publication still require the
seal. Leave the option off (the default) if there is little idle time or
memory is tight. The extra Link key and device allocations can coexist
with the kernel prover and are outside the planner's memory estimates.

Each early proof emits a `stream_link` event. The `stream_proofs` event
reports their count as `early_links` and total time, including key setup,
as `early_link_seconds`. The usual post-seal `job` event for a reused Link
has `created: false`. Use `--stream --stream-links` with the smoke test
to check this path.

## Prove an extension with one command

On a fresh machine with Ubuntu 24.04 or newer, an NVIDIA driver from 580 on and
root or sudo, this installs the CUDA compiler, builds both parts, unpacks the
[Mathlib publication](../../examples/mathlib/) and proves a small example on top
of it.

```sh
git clone https://github.com/zksecurity/vlean && vlean/scripts/gpu/setup.sh
```

Then prove an export on top of Mathlib, or on top of any publication that goes
on from it.

```sh
~/vlean-gpu/prove theorem.ndjson --initial ~/vlean-gpu/Mathlib.vlean \
    --work-dir theorem.work -o theorem.vlean
```

The arguments and the result are those of `vlean prove`. Give the layers below
the initial publication with `--base`. The installed Mathlib publication is
found without it. The command chooses the units to record, the sizes of the
batches and the settings of the worker from the GPU, the processors and the
memory of the machine or container.

The work does not end with the command or the connection that started it. The
same command follows running work, or goes on from the finished recording and
kernel proofs after a failure. `prove --stop theorem.work` ends the work. Keep
the logs in the work directory for a diagnosis.

## Multiple devices

### Stream a direct plan to several GPUs

On Linux, build with `cuda-recursion` and set `VLEAN_GPU_DEVICES` to the
number of GPUs to use. The coordinator uses the first N numeric entries
of `CUDA_VISIBLE_DEVICES`, or ordinals starting at zero if it is unset.
The device budget applies to each GPU. Use a value that the smallest
device can sustain. The host budget is shared.

For a machine with ample memory, benchmark the pinned backend's
`VPMM_PAGE_SIZE=33554432` against its default. This is a byte count and
must be a multiple of the device's allocation granularity. Larger pages
can increase peak VRAM and move more allocations to `cudaMallocAsync`.
The planner does not model this change. Leave headroom and measure each
card. On the [four-card Mathlib test](../../docs/gpu-proving.md), larger
pages and retaining the publication openings both reduced elapsed time.

```sh
CUDA_VISIBLE_DEVICES=0,1,2,3 VLEAN_GPU_DEVICES=4 \
  VPMM_PAGE_SIZE=33554432 VLEAN_GPU_EARLY_PUBLICATION=1 VLEAN_GPU_IMPORT_OPENINGS=1 \
  VLEAN_GPU_FAST_PLAN=1 VLEAN_GPU_DIRECT=1 VLEAN_GPU_DAG_SIZING=1 \
  VLEAN_GPU_PLAN_JOBS=4 VLEAN_GPU_STREAM_LINKS=1 \
  RAYON_NUM_THREADS=32 VLEAN_GPU_DEVICE_THREADS=8 \
  target/release/vlean-cuda-worker "$out/work" \
    --stream "$out/input.vreg" "$export" "$device_mib" "$host_mib" \
    --no-certificates --publish "$out/result.vlean"
```

One planner admits batches in export order. Each GPU has a separate process
and takes the next batch when it is free. The coordinator sends the packed
witness over a private Unix socket. It charges the worker estimate plus
the bulk transfer until the child releases its inputs. Leave additional
memory for the keys, CUDA contexts, export, recorder and early publication.
Set `VLEAN_GPU_DEVICE_THREADS` to budget Rayon threads per child. It
defaults to the coordinator's pool size.

With `VLEAN_GPU_STREAM_LINKS=1`, each child also proves the corresponding
Link after each K job. Otherwise the first GPU does all Links after the
stream. The coordinator checks the sealed plan and all cached Links,
runs the Joins on the first GPU and authenticates the publication.
Job logs may interleave. Match them by stage and batch index. The
`device_job` event identifies the GPU, transfer time and elapsed time
through optional Link completion. The `device_team` event reports the
total handoff time including waits for a free worker or host memory.

This mode requires direct lowering and device expansion. For differential
trace checks use the ordinary single-device path. Leave `VLEAN_GPU_DEVICES`
unset for that path. Setting it to 1 measures the cost of the same
interprocess transfer used with multiple devices.

Run `python3 scripts/check-cuda-prover.py --stream --stream-links --devices 4`
to check dispatch, offline reuse and strict verification on four GPUs.

### Shard a sealed plan

Use the shard launcher on a sealed plan. Each worker sees one device from process startup. This example allows four concurrent 46,080 MiB worker reservations. Set the total to fit the host, including any container limits. Budget Rayon threads per worker.

```sh
RAYON_NUM_THREADS=16 python3 scripts/prove-cuda-shards.py "$out/work" \
    --devices 0,1,2,3 --host-mib 184320 --recursive
```

The launcher holds the parent lock, hard-links inputs into separate shard directories and collects verified K proofs. Each distinct proof key is assigned in descending order of padded cell count to the least loaded shard. Duplicate keys stay together. The launcher reports estimated cells per shard. Rebuild the worker and update the launcher together so they agree on assignments. Recursion runs on the first device after collection. The `cuda` feature alone supports K proofs. Use `cuda-recursion` for `--recursive`.

To exercise the same workflow on one card, pass `--devices 0 --shards 4`. This was tested on a single 5090, including a second run with identical proof hashes. The [physical GPU measurements](../../docs/gpu-proving.md) use the streaming coordinator above.
