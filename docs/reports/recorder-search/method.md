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
