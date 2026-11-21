# Measuring the stalled admissions

The two baseline groups use the pinned export and the release coverage binary
with SHA-256 57e01de4db21e522920f9338f4de8e0f77d0731e367355f4cb45bcef45f133b9.
The worker checks each selected declaration after loading its prefix. The
native-to-native-checked interval measures the deciding Rust port, including
two socket notifications. Prefix loading is timed separately. Each worker had
3,072 MiB private memory, 2,097,152 live rows and a 12 s diagnosis window.
Three workers shared the loader in a 14 GiB systemd scope. Both machine_slot
locks in scripts/judgment-split-demo.py covered each group. baseline.ndjson
records the host's 1, 5 and 15 minute loads at dispatch.

sample.c installs a 50 Hz CPU timer at fork. The handler records up to 64
return addresses. summarize.py uses executable-relative offsets and the
matching nm symbol table. Inclusive counts overlap and a deep stack may hide
its outer frames. The counts identify work during the initial recording window.
G4's separate runs supply the full 240 s outcomes. small.ndjson and rest.ndjson
retain the 45 most frequent inclusive frames and 15 most frequent sampled
leaves. The port column includes small IPC and observation overhead.

probes.patch is a diagnostic build patch for the baseline source. It counts
searches, row attempts, rows actually removed by rollback, repeated failed
iota/projection keys and the largest literal expanded to a constructor. A
repeated key can include an inexpensive non-recursor miss. These counters
measure distinct aspects of failed search and cannot by themselves attribute
the wall time to any one kind of miss.

To reproduce the baseline profiles on Linux x86-64, build vlean-coverage in
release mode at the G4 commit. Apply coverage-driver.patch to a diagnostic copy
of scripts/coverage.py at target/g6/profile.py. Build sample.c with
`gcc -shared -fPIC -O2 sample.c -o sample.so -ldl`. Set VLEAN_COVERAGE_BINARY
to a wrapper that launches the release worker with LD_PRELOAD set to that
library and G6_SAMPLES set to an empty directory for the raw PID files. Run
the driver with the indices from each profile, --jobs 3 --seconds 12
--max-rows 2097152 --private-mib 3072 --working-set-mib 12288
--delegated-memory in the delegated memory scope. Place the PID files in
target/g6/stacks and the output of `nm -nCS --defined-only` on the sampled
binary in target/g6/symbols. Pass target/g6 followed by the units.ndjson
paths to summarize.py. Do not preload the sampler for regression timings.

The separate 8 s counter runs used the same 17 indices and memory scopes.
counters.ndjson records the last complete 32,768-call snapshot for each worker.
Across all 17 runs, rollback discarded 1.73–2.88 million rows by that snapshot,
over 93% of all row attempts in every run. Between 98.2% and 99.9% of failed
iota/projection lookups repeated an earlier expression, mode and operation.
The largest natural literal passed to constructor expansion in the arithmetic
targets had 3 bits (34333), 6 bits (56673), 3 bits (4275) and 1 bit (4285).
The initial bottleneck is constructing and discarding reduction witnesses.
These samples give no evidence of structural iteration over a 64-bit modulus.
A later phase of a previously censored run can have different costs.

The measured G6 worker has SHA-256
a378c69c92ef6f2ca51b071905f196155475d96ef6b974c133b3680f56176e52.
Build the recorder source at 5a3062a with
`cargo build --release -p vlean-coverage` (default features, release profile).
memo-worker was a copy of target/release/vlean-coverage. The measurement used
the driver changes in coverage-driver.patch without the sampler or counter
features, and the same systemd settings with a 240 s per-unit budget. The
driver command, input hash, load averages and caps appear in
recordings-summary.json. Its commit field identifies the checkout at launch;
intervening commits after the build changed documentation only.

The full-duration retry of 3679 used the measured G6 worker with the CPU
sampler and one worker. It reached 3,161,264 KiB private at 22.74 s with a
1/5/15-minute dispatch load of 1.76/2.33/3.31. All 100 final samples were
inside the recorded iota attempt. Sixty-five included structural substitution
(instantiate_memo), 30 computed free-variable bounds and 28 constructed rule
fields. The full run had 1,125 samples. The failure occurred while reducing
the recursor's major argument and building its structural witnesses, before
certificate serialization or replay. CPU samples locate the active operation,
but do not attribute retained bytes to individual allocations.
memory-limit.ndjson contains the full and final-100 summaries, in that order.
The second uses the same command as the first with --last 100.

For the cut screens, native() from scripts/judgment-split-demo.py read the
saved coverage scan and certificate directory. It ran judgment_cut CERT
250000 --memory-mib 10240 --native with 120 s per candidate declaration,
including the initial full trace, search and glue-back. A successful split
also replays the glued certificate. The screen runs inside an 8 GiB process
scope and charges prospective K workers against the 10 GiB budget. The three
original cut deadlines were rescreened sequentially. Groups of new recordings
used two cutter processes under the common cross-checkout lock.

The extended sample uses twenty new draws in each of the long_failure and
short_failure strata. extension.json specifies the populations through the
original G4 frame, draw order and seed. The fifty-unit first-pass check uses
a separate seed and a simple random sample of the 50,923 historical-only
units in the frozen G4 index. first-pass-selection.json identifies the frame
by commit and SHA-256. The historical graph has 58,547 admission units and
59,979 names. The two samples measure distinct populations.

Each group used the measured G6 release worker, the 240 s / 3,072 MiB private
recorder cap, three recorder workers, the G4 native cut screen and the pinned
export. Archive each resulting unit with its recorder timings and load,
classification, cutter receipt and measured interfaces. The importer address
index maps measured imports back to their owning declarations. The strict
count rechecks paired addresses and core digests against the pinned metadata.
