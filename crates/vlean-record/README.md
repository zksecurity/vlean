# The derivation graph of a Lean library

`vlean-record` imports a Lean NDJSON export once and writes **one file for the
library**. Each declaration or complete inductive block is a unit. Units refer
to common derivation steps, and each step names the steps that provided its
premises. The file is the same for every worker count at a given partition
size. The [`vlean-dag` README](../vlean-dag/README.md) specifies the format
and shows how to read it without this crate.

## Record, query and replay

From the repository root, try the small fixture first.

```sh
cargo build --release --locked -p vlean-record --bins --examples
target/release/vlean-record tests/lean/InitSelected.ndjson /tmp/init.vreg 4
target/release/examples/overlap /tmp/init.vreg id 1048576
target/release/examples/replay /tmp/init.vreg 1048576
```

The writer takes an NDJSON path or `-` for stdin, a **new** file path, and a
positive number of recording workers. Recording has no row limit. A refusal
stops export. A partial file has no valid checksum.
The CLI rejects importer skips and unresolved dependencies. The lower-level
`Recorder::load` API also serves the planner, which handles skips separately.

```sh
set -o pipefail
zstd -dc library.ndjson.zst | target/release/vlean-record - library.vreg 8
```

By default the CLI embeds the exact NDJSON bytes needed for declaration
openings and publication. It copies the export to a staging file beside the
output, imports from that copy and appends the graph. The finished recording
appears at the output path in one step. `--standalone` selects this format
explicitly.

For an output named `library.vreg`, the staging file is
`library.vreg.recording-PID`. A killed recorder can leave a partial file
there. Remove it once the recorder has stopped. If the final hard link fails,
the error names the completed file so you can move it to a new path.

Use `--bare` to write the graph directly and keep the original export separate.
This is the format for following live partitions on the GPU. `--units` implies
`--bare` and cannot be combined with `--standalone`. The library methods
`Recorder::export` and `Recorder::export_partitioned` continue to write bare graphs.

The import uses the available cores regardless of the worker count. It reads the
input as a stream and holds a bounded number of undecoded lines. Rows are
decoded on up to eight threads and validated in input order, so an invalid
input reports its first bad line.

Workers share the imported expression arenas and frozen interfaces. Each
records one admission at a time against the preceding declarations, with
private scratch space. Instantiation and abstraction check the input once
per walk and reuse results within a recording. Across admissions a worker
reuses checked interface hashes and imported expression digests. The latter
are keyed by expression ID and universe context in the same input arena and
export. Scratch expression IDs are never eligible. A separate bounded table
caches application and binder digests by node kind and ordered child hashes.

Each unit still has its own complete certificate. Common derivations can
therefore cost time to construct and replay in several units even though the
graph stores them once. The recorder resets its caches between partitions.

## Recording partitions

`--partition-size N` groups consecutive units in export order. The default is
4,096 units. A whole inductive block counts as one unit. There is no row cap.
Use `--partition-size all` for one graph over the full input.

```sh
target/release/vlean-record library.ndjson library.vreg 16 --partition-size 2048
```

By default all workers share one exact index for the current partition. The writer finishes
its tables and releases its index and staging files before starting the next.
Only the imported environment and its declaration prefix carry over. A later
unit may import an earlier declaration across the boundary. An identical
derivation in two partitions occupies one copy in each. Smaller partitions
reduce peak scratch space and can increase total output and work. A partition
can feed many K proofs, each sized independently by the planner.

### Record selected units

`--units FILE` records only the listed units. The file has one zero-based
unit index in export order on each line, strictly increasing and without
blank lines.

```sh
printf '3\n17\n42\n' > units.txt
target/release/vlean-record library.ndjson selected.vreg 8 --units units.txt
```

The whole export is still imported, and a selected unit can use every earlier
declaration. Unselected ones appear as imports without a unit. The output
numbers the selected units from zero and partitions them by that number, so
keep the list to map them back. It carries the SHA-256 of the full export but
does not cover it, so it cannot replace a full registry when planning.

### Record several partitions at once

A long declaration can keep one worker busy after all other workers have
finished a partition. Set `VLEAN_RECORD_PARTITION_JOBS` to let other pools
record later partitions during that time. The following example divides
48 recording workers into four pools of 12.

```sh
VLEAN_RECORD_PARTITION_JOBS=4 VLEAN_RECORD_PROGRESS=1 \
  target/release/vlean-record library.ndjson library.vreg 48 --partition-size 4096
```

The default is one pool. The number of pools cannot exceed the number of
workers or partitions. Each pool keeps its installed declaration prefix and
takes the next available partition. Pools split the index budget and share the
allowance for active certificates. Each worker reports its live row count
every 4,096 rows. A pool processing a large unit can use spare capacity from
other pools. At the shared threshold all pools delay new admissions until
enough active work finishes. The allowance does not limit an individual unit.

With more than one pool, set `VLEAN_RECORD_SHARED_WORKERS=1` to let workers
move between partitions. The oldest partition with unclaimed units gets
the available workers. When its queue drains, workers can start the next
partition while long units finish. The last worker starts graph layout
with any free helpers, within the worker limit. The index budget, admission checks and output order stay
the same. This can help when the amount of work varies by partition.
It can also leave fewer threads for layout or interning one very large
unit. The default (`0`) keeps workers in their own pools.

Each pool stages its graph in an unnamed file alongside the output. At most
twice the pool count of partitions can be in progress or awaiting append.
Budget disk space for these graphs and each active index in addition to the
output. The writer appends graphs in export order, with each checksum last.
A following prover can consume each completed partition. The partition
boundaries, IDs and checksums are independent of the number of pools.
Use the `Staged units` and `Appended units` progress lines to distinguish
completed work from the prefix available to the reader.

## Parallel export

Within a pool each worker takes the next unclaimed unit, records it and replays its
certificate to find the providers of its premises. It interns records directly
in the shared index. With one recording worker on a multicore machine, the
calling thread indexes completed units while that worker prepares the next one.
Up to eight units can wait between the two threads. With one CPU available,
the worker also handles indexing.

The index has 4,096 independently locked buckets. Each thread caches recent
exact matches locally. A hash or a 32-bit tag only picks
candidates. Reuse requires equality of the complete keys.

Workers intern providers before consumers. They use temporary handles for
references and record the earliest use of each handle in input order. For
example, if unit 50 finishes before unit 20 and both need the same derivation,
unit 20 still determines its position in the file. The writer stages both
candidates and keeps the earliest. Mutually dependent rows are interned together.

After recording a partition, the exporter releases the lookup index. It counts first uses
in consecutive ranges of the input, computes their starting offsets, and assigns
final IDs in parallel. It resolves lists by their final contents, measures column
widths and writes disjoint ranges of each table. Each graph has a SHA-256 checksum. For multiple partitions the
file checksum covers the header and the ordered graph checksums.

Set `VLEAN_RECORD_PROGRESS=1` to print the number of completed units, the length
of the completed input prefix, and elapsed time by stage. Worker seconds add
the elapsed times of concurrent workers and can exceed wall time. The clock
for final output starts after the recording workers finish.

### Memory and scratch storage

The exporter uses the memory available after import, including Linux cgroup v2
limits when visible. It budgets 40% for resident index slots. The index uses
eight bytes per slot, with spare capacity for growth. Resident tables below
4 MiB use the process allocator so it can reuse buffers across partitions.
Larger tables use anonymous mappings and request huge pages on Linux.
The budget counts live slot bytes. The allocator can retain freed buffers,
so RSS may be higher. Beyond the budget, tables
can use files backed by the OS page cache. Key bytes spill to an append-only
file. The remaining scratch files hold temporary handle mappings and staged
records. They live in the output directory and are unlinked immediately. Only
the finished graph is needed for reading.

Use `--index-mib N` to lower the slot budget. For example, the following
command keeps up to 8 GiB of slots in anonymous memory. Use zero to back all
slot tables with files. In Rust, `Recorder::export_partitioned` takes
the limit in bytes. Both settings produce the same graph as the default.

```sh
zstd -dc library.ndjson.zst | target/release/vlean-record - library.vreg 8 --index-mib 8192
```

The slot budget covers one part of memory use. The importer streams lines but
keeps the expression store and declaration interfaces available for random
access. Workers release each certificate after encoding it. The exporter
keeps segment metadata and resolves lists in memory during final layout.
File-backed pages also count towards RSS while cached. If the index exceeds
the page cache, lookups can turn into random reads. Prefer a local SSD for
the output directory. With `VLEAN_RECORD_PROGRESS=1`, the end of recording
reports total slot bytes (`slots`) and anonymous slot bytes (`slots_in_ram`).

The scheduler delays new admissions when the estimated memory of active
certificates reaches 20% of the starting headroom, using 2 KiB per live row.
Multiple pools sample this headroom once before recording. A single pool
resamples it at the start of each partition.
This estimate does not cap total memory. Units already running may grow, and
a single large declaration must still fit. Reduce the worker count if several
large declarations compete for memory. Leave room on disk for concurrent
scratch files and the output. A copy-on-write filesystem may not honor space
reservations for mapped scratch files.

## Theorem witnesses

The native checker checks the original declaration first. When a theorem's
conclusion and the final proof application use opposite orders for the same
two universe parameters in `max`, the recorder can try a proof using the
statement's order. This avoids unfolding a chain of definitions just to
compare two universe spellings. A fresh checker checks that proof against
the original statement before recording it. Replay checks the proof stored
in the certificate.

Only theorem witnesses can differ this way. The input, statement, constant
references and axiom set stay unchanged. A theorem address commits to the
statement. Definition and opaque values are part of their addresses and are
always recorded as supplied.

## What is shared

The writer replaces local references with partition-local IDs. It compares all
encoded bytes before reusing a record, including on hash collisions. Public
symbols use name digests within one export. Private symbols stay local to their
unit. Slot openings are separate from symbols and preserve the information
available to each unit.

Rows and steps have separate IDs. Two rows are equal if all operands and ranks
are. Two nodes are equal if their rows are and the same nodes or imports provide
the same premises. A rank alone does not identify a provider, because several
rows can have it.

In Rust, use `Registry::open(path, directory_limit)`, inspect `roots()` and
`input_sha256()`, then call `read(index, limit)`. It returns the exact
certificate, the row and node ID of each rule, its premises by position, and the
partition-local IDs of the local objects. The registry gives row and node IDs
disjoint ranges across partitions. Object and symbol IDs are scoped to
`Derivation::partition`. `visit_node_ids` and `visit_rule_ids` stream the
IDs of a unit in recorded order without decoding it. Limits are in bytes read.
`partitions()` gives access to the raw tables where every ID is partition-local.

The `overlap` example reports the ten other units that share the most rows with
one unit. Its last argument is a byte limit. The `replay` example checks the
whole file, replays every certificate and compares the recorded premises with
those that the replay used.

The file and all its metadata are untrusted. Check the input identity and the
requested statement, including how imports are discharged, before accepting any
result. Local replay alone does not prove the library.

## Plan and prove from a recording

Record once and use the same file with either prover.

```sh
cargo build --release --locked -p vlean-cli -p vlean-record -p vlean-gpu-plan
target/release/vlean-record library.ndjson library.vreg 8
target/release/vlean plan library.vreg
target/release/vlean prove library.vreg -o library.vlean
target/release/vlean-gpu-plan plan --registry library.vreg --output gpu-work
```

For a bare graph, pass `library.ndjson --registry library.vreg` to the CPU
commands or add `--export library.ndjson` to the GPU planner. See the
[GPU instructions](../vlean-cuda-worker/README.md) for streaming, proving
and publication.

With just an NDJSON input, the CPU command first uses this recorder to build
`planner-graph.vreg` in the work directory. It records only the requested units,
skipping those supplied by the initial tree. The accompanying `planner-graph.json`
identifies that request and any recording failures. A unit without a derivation
has no rows in this private graph. Use a complete recording for other runs.

The planner checks the export's SHA-256 and the ordered members of each unit. It
builds the certificate of a group from the saved nodes and replays it, so no
derivation is recorded again. A shared reduction costs one row per K proof
that uses it. Structural rows tied to an admission interval need a separate
instance in each such interval, even within one K proof.

The planner chooses groups within each partition independently. It compares its usual ranges
with resized ranges in export order and two greedy layouts. One starts with
providers. The other starts at the end with consumers, then moves units to groups
where they share more nodes. Moves respect the dependency order. For large graphs
the planner samples the same IDs across all units. It changes proposals only when
it estimates at least 2% fewer rows and no increase in the number of groups.
Fewer rows do not always mean fewer padded cells.

An explicit `--record-rows` or a library selection by name or prefix keeps export
order and still builds certificates from the graph. Splits, retries and repairs
of ordinary batches use the same graph.

Different groupings can change the order of the leaves and the final root.
Use a separate work directory to compare layouts. The plan pins the registry
checksum alongside the export and budgets. Changing the checksum requires
replanning.

To compare the actual row counts, imports and padded cells before committing
to a proof, run both plans with the same budgets in separate directories.

```sh
cargo build --release --locked -p vlean-plan --example overlap_packing
target/release/examples/overlap_packing library.ndjson plain.work 250000 10240
target/release/examples/overlap_packing library.ndjson packed.work 250000 10240 library.vreg
```

## Measure a full input without storing the output

```sh
set -o pipefail
zstd -dc library.ndjson.zst | target/release/examples/library 8 > results.jsonl
python3 crates/vlean-record/examples/summarize.py < results.jsonl > summary.json
```

This diagnostic emits and normalizes every addressable unit, then discards
its certificate. It continues after a refusal and reports the name and error.
The summary rejects missing or duplicate unit outcomes. Import and recording
times are reported separately. Recording includes normalization, sampling
and progress output, and excludes the file writer and replay.

To estimate overlap without keeping the global index, the diagnostic replaces
each ID with a structural 64-bit fingerprint and samples one rule fingerprint
in 4,096. Multiply the number of distinct sampled fingerprints by 4,096 to
estimate the number of distinct normalized rows among successful units.
The summary also counts sampled fingerprints seen in multiple units. These
are estimates. The registry writer never uses sampled equality.

To isolate recording and materialization, run the following command.
It emits one certificate per addressable unit and discards it. Each worker
count starts with empty caches over the same imported library.

```sh
target/release/examples/throughput library.ndjson --all 1 4 8 16
```

For a fixed comparison with earlier planner measurements, run

```sh
python3 crates/vlean-record/examples/init-sample.py > /tmp/jobs.json
target/release/examples/throughput init.ndjson /tmp/jobs.json 1 2 4 8 16
```

This isolates the existing planner's `Recorder::emit` path and materialization on
4,002 units of Lean 4.36 Init, SHA-256
`93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`.
The original 16 jobs produce 8,353,981 rules. Wall time includes worker setup
and certificate disposal. Import, registry normalization, serialization, replay
and proving are excluded.
