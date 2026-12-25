# Recording Lean derivations

`vlean-record` loads a Lean NDJSON export once and records whole admission units.
A unit is one simple declaration or one complete inductive block. The planner uses
the same `Recorder::emit` path for tentative batches and keeps its existing replay,
resource limits and proof scheduling.

## Write an archive

From the repository root, try the small fixture first.

```sh
cargo build --release --locked -p vlean-record --bins --examples
target/release/vlean-record tests/lean/InitSelected.ndjson --nodes=50 /tmp/init-records 2 1000000
```

The arguments are the input, grouping, new output directory, worker count and an
optional live rule limit per worker. The grouping can be either of the following.

- `--nodes=N` groups all addressable units in export order. It sums the number
  of distinct expression nodes in each unit. A large unit stays intact. The sum
  is a scheduling estimate, never a bound on the number of rules.
- A JSON file gives explicit batches. For example, `[{"indices":[0,1],"rows":200},{"indices":[2]}]`
  records two batches. Indices start at zero in `Recorder::declarations()` after
  filtering out units the importer could not address. An optional row count
  prioritizes large jobs. Each batch must be nonempty and contain unique indices.
  Supply the desired admission order. In particular, put dependencies selected
  in this batch before their users.

Each worker reads the shared input and has its own scratch space and environment.
Every selected declaration is withheld until its admission succeeds. Other
declarations in the prefix through the last selected unit are available as imports.
Facts, ranks and local identities are shared within a batch. Across batches, the
recorder makes no assumption that a judgment has already been proved. A single
large job therefore occupies one worker. Limit workers according to peak memory
per batch. The row limit does not bound scratch memory.

## Archive version 1

The directory contains `manifest.json` and one ordinary `vlean-cert` bincode
file per batch, numbered `0.bin`, `1.bin`, etc. Files are numbered in request
order even when the last one finishes first. The writer creates a new directory
and publishes the manifest by rename after flushing all files. A failed run can
leave a partial directory without a manifest.

The JSON object contains `version` (1), `input_sha256` (digest of the exact
NDJSON bytes), and `batches` (an ordered array). Each entry contains `indices`,
`rows` (final rule count), `bytes` and `sha256` (digest of the corresponding
binary). Both SHA-256 values are arrays of 32 bytes. There are no timestamps or
machine-specific paths.

Use `Archive::open` and `Archive::read(index, byte_limit)` to load individual
certificates. Checksums detect corruption. The manifest and the certificate are
untrusted. Check input identity, replay with `vlean_refcheck::check` and verify
the actual imports and exports against the intended statement before using a
recording. Successful recording alone makes no claim of proof or completeness.
For streaming consumers, `Recorder::record` runs the sink on the worker that
owns the certificate and releases that certificate when the sink returns.

## Measure recording and sharing

```sh
python3 crates/vlean-record/examples/init-sample.py > /tmp/jobs.json
target/release/examples/throughput init.ndjson /tmp/jobs.json 1 2 4 8 16
```

The fixed sample uses Lean 4.36 Init with SHA-256
`93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`.
It covers 4,002 units in 16 batches, with 8,353,981 rules. The throughput
example imports once, then measures each worker count separately. Wall time
includes worker setup and certificate disposal. The sum of per-job emission
times excludes disposal. Both exclude import, serialization, replay and proving.
The example has a live limit of 6,500,000 rules per batch.

For a library sweep that discards certificates and retains diagnostics, run

```sh
set -o pipefail
zstd -dc library.ndjson.zst | target/release/examples/library 8 15500 1000000 > sweep.jsonl
python3 crates/vlean-record/examples/summarize.py < sweep.jsonl > summary.json
```

The three numbers set workers, input node target and live rule limit. A failed
group is subdivided to isolate refusals. The summary checks that every addressable
unit has exactly one outcome, counts recorded rules and lists refused units.
Inspect importer skips separately. The sweep wall time includes retries,
fingerprinting and progress output. It does not include decompression and import
before workers start.

The diagnostic samples **typing judgments** provided by Check and Infer rows.
It restricts both subject and type to terms without loose bound variables or
free variables. It normalizes local expression, level, array and slot numbers
using structural fingerprints and constant name digests within one export.
For each judgment kind, subject and result, it retains one in 256 fingerprints
and counts each at most once per batch. Subtract sampled distinct fingerprints
from sampled batch occurrences to estimate repeated work in the sample.
A common result can have several derivations. These 64-bit fingerprints are
diagnostics only and never influence the recorder or verifier. Their overlap
does not directly predict savings in total rows or time.
