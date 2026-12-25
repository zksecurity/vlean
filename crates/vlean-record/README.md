# The derivation graph of a Lean library

`vlean-record` imports a Lean NDJSON export once and writes **one file for the
library**. Each declaration or complete inductive block is a unit. Units refer
to common derivation steps, and each step names the steps that provided its
premises. The file is the same for every worker count and there is no partition
to choose. The [`vlean-dag` README](../vlean-dag/README.md) specifies the format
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

The import uses the available cores regardless of the worker count. It reads the
input as a stream and holds a bounded number of undecoded lines. Rows are
decoded on up to eight threads and validated in input order, so an invalid
input reports its first bad line.

Workers share the imported expression arenas and frozen interfaces. Each
records one admission at a time against the preceding declarations, with
private scratch space. A worker keeps a cache of digests of imported
expressions across admissions. It compares expression IDs and universe
contexts within the same input arena and export. Scratch expressions are
never eligible. The writer also reuses each rule's field layout across roots.

A worker can run ahead by up to 64 queued results and
waits after reaching 32,768 queued rule occurrences, so it can have at most
one oversized term in flight. One writer interns the results in export order.
Large terms can still exhaust memory. Reduce the worker count if several large terms
would otherwise compete for memory. Workers also replay each certificate to find
out which earlier row provided each premise.

New records first go to a scratch file, since the field widths are only known at
the end. A last pass moves them to their tables and frees the scratch file as it
goes. A lookup index of 256 hash tables finds repeated records. The tables start
in RAM and take at most 256 MiB there. Each moves to a memory-mapped file as it
grows, after about 12.6 million records in total. The kernel can reclaim the
mapped pages, but lookups are random, so recording slows down once the index no
longer fits in free memory. The index takes 21 to 43 bytes per record, plus one
table during growth. Its space is reserved in advance, so a full disk stops the
export with an error. A copy-on-write filesystem may not honor that reservation.

Both are unnamed files in the directory of the output and disappear when the
writer exits. Allow room there for the output, the index and a scratch file of
about the size of the output. Only the output is needed for reading.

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

The writer replaces local references with file-wide IDs. It compares all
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
global IDs of the local objects. `visit_node_ids` and `visit_rule_ids` stream the
IDs of a unit in recorded order without decoding it. Limits are in bytes read.
`dag()` gives access to the tables.

The `overlap` example reports the ten other units that share the most rows with
one unit. Its last argument is a byte limit. The `replay` example checks the
whole file, replays every certificate and compares the recorded premises with
those that the replay used.

The file and all its metadata are untrusted. Check the input identity and the
requested statement, including how imports are discharged, before accepting any
result. Local replay alone does not prove the library.

## Plan with a registry

On Linux with systemd, use the same registry when planning and proving.

```sh
cargo build --release --locked -p vlean-cli -p vlean-record
target/release/vlean-record library.ndjson library.vreg 8
target/release/vlean plan library.ndjson --registry library.vreg --work-dir library.work
target/release/vlean prove library.ndjson --registry library.vreg --work-dir library.work -o library.vlean
```

The planner checks the export's SHA-256 and the ordered members of each unit. It
builds the certificate of a group from the saved nodes and replays it, so no
derivation is recorded again. A shared reduction costs one row per K proof
that uses it. Structural rows tied to an admission interval need a separate
instance in each such interval, even within one K proof.

The planner also uses the nodes to choose groups. It compares its usual ranges
with resized ranges in export order and two greedy layouts. One starts with
providers. The other starts at the end with consumers, then moves units to groups
where they share more nodes. Moves respect the dependency order. For large graphs
the planner samples the same IDs across all units. It changes proposals only when
it estimates at least 2% fewer rows and no increase in the number of groups.
Fewer rows do not always mean fewer padded cells.

An explicit `--record-rows` or a library selection by name or prefix keeps export
order and still builds certificates from the graph. Without `--registry` the
planner keeps export order and records each group.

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
