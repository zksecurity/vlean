# A shared registry of Lean derivations

`vlean-record` imports a Lean NDJSON export once and writes **one file for the
library**. Each declaration or complete inductive block has a root. Roots refer
to a common pool of normalized nodes and rule rows. The order and identity of
the roots are independent of the worker count. There is no partition to choose.

## Record, query and replay

From the repository root, try the small fixture first.

```sh
cargo build --release --locked -p vlean-record --bins --examples
target/release/vlean-record tests/lean/InitSelected.ndjson /tmp/init.vreg 4
target/release/examples/overlap /tmp/init.vreg id 1048576
target/release/examples/replay /tmp/init.vreg 1048576
```

The writer takes an NDJSON path or `-` for stdin, a **new** file path, and a
positive number of recording workers. Recording has no row limit. A refusal stops export. A partial file has no valid footer.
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
would otherwise compete for memory.

The temporary lookup index is a set of 256 hash tables. They start in RAM and
take at most 256 MiB there. Each moves to a memory-mapped file as it grows,
after about 12.6 million nodes in total. The kernel can reclaim the mapped
pages, but lookups are random, so recording slows down once the index no
longer fits in free memory. The files are unnamed, live in the directory of
the output, and disappear when the writer exits. They take 21 to 43 bytes per
node, plus one table during growth. Space is reserved in advance, so a full
disk stops the export with an error. A copy-on-write filesystem may not honor
that reservation. Allow room for both the output and the scratch index. Only
the output is needed for reading.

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
encoded bytes before reusing a node, including on hash collisions. Expression
and level nodes, arrays, axiom sets, slot symbols and openings, imports,
digests, rule shapes and rule instances can all be shared. Public symbols
use name digests within one export. Private symbols stay local to their
admission unit. Separate slot openings preserve the information available
to each term. Aliases preserve distinct local identities when two equal
objects appear twice in the same store.

Rule equality includes all typed operands, natural fields, ranks and premise
ranks. A shared row saves storage and identifies potential reuse across terms.
It does not establish that the terms had the same premises available. The
recorder still derives each term independently. A rank is a height, and many
providers can have that height. To resolve actual premise lookups use
`Derivation::dependencies`, which runs the reference checker.

The `overlap` example scans roots for exact shared rule IDs and reports the ten
other roots with the most overlap. Its last argument is a byte limit. The
`replay` example reconstructs and checks every root. In Rust, use
`Registry::open(path, directory_limit)`, inspect `roots()` and `input_sha256()`,
then call `rule_ids(index, limit)` or `read(index, limit)`. To scan very large
terms, `visit_rule_ids(index, limit, visit)` streams the IDs in order, including
repeats, without decoding the local store layout. This scan still charges
the whole term frame against the byte limit. The registry and all its metadata are untrusted.
Check the input identity and the requested statement, including how imports
are discharged, before accepting any result. Local replay alone does not
prove the library.

## Plan with a registry

On Linux with systemd, use the same registry when planning and proving.

```sh
cargo build --release --locked -p vlean-cli -p vlean-record
target/release/vlean-record library.ndjson library.vreg 8
target/release/vlean plan library.ndjson --registry library.vreg --work-dir library.work
target/release/vlean prove library.ndjson --registry library.vreg --work-dir library.work -o library.vlean
```

The planner checks the export's SHA-256 and the ordered members of each
root. It compares its usual ranges with resized ranges in export order
and two greedy layouts. One starts with providers. The other starts at the
end with consumers, then moves units to groups where they share more rows.
Moves respect the dependency order. For large registries, the planner
samples the same IDs across all roots.

Several declarations in one K proof can use the same recorded derivation.
An identical registry row in two K proofs still costs a row in each proof.
The registry estimates potential savings. It does not authorize a premise.
Each group still goes through recording, reference replay and
the proof budget checks. Fewer rows do not always mean fewer padded cells.
The planner changes proposals only when it estimates at least 2% fewer rows
and no increase in the number of groups.

Without `--registry`, the planner keeps its usual export-order proposals.
An explicit `--record-rows` or a library selection by name or prefix also
keeps export order.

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

## File format, version 1

- The eight-byte magic is `VLEANRG1`.
- Frames consist of a little-endian u32 payload length and a Postcard payload.
  A global ID is the u64 file offset of the frame's length. The writer emits
  interned `Node` frames followed by a `Term` frame for each root. The latter
  lists rule occurrences and the local store layout needed for exact
  reconstruction. Node and term schemas are in `src/registry/normalize.rs`.
- The last frame holds the `Directory` from `src/registry/mod.rs`. It includes
  the SHA-256 of the exact NDJSON input, ordered root names and offsets, and
  occurrence and unique node counts.
- The footer contains the little-endian u64 directory offset followed by the
  SHA-256 of all preceding bytes including the offset. Opening scans the file
  once to detect corruption. No sidecar or temporary database is needed.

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
