# Reproduce the G7 diagnostic files

Run from the repository root with the pinned export at
`target/c3-native-init.ndjson`. The destination for each invocation must be
new. The driver writes archives, raw measurements and summaries under that
destination. Run one step at a time. It bounds memory, wall time and swap for
each worker. Archived source trees use separate Cargo build directories so
historical examples cannot replace current workspace artifacts. All Rust builds use the locked offline dependencies.

| Output | Command |
|---|---|
| port-steps.ndjson | `docs/reports/init-row-census/g7/reproduce.sh port target/g7/repro-port` |
| projection-check.json | `docs/reports/init-row-census/g7/reproduce.sh projection target/g7/repro-projection` |
| limit-48690.json | `docs/reports/init-row-census/g7/reproduce.sh limit target/g7/repro-limit` |
| air.ndjson | `docs/reports/init-row-census/g7/reproduce.sh air target/g7/repro-air` |
| proofs.json | `docs/reports/init-row-census/g7/reproduce.sh proofs target/g7/repro-proofs` |
| g4-verifications.json | `docs/reports/init-row-census/g7/reproduce.sh g4 target/g7/repro-g4` |

The port and projection steps build the original diagnostic examples against
9d6f0aa. The patch adds the decision counters and the bincode reader's build
dependency. The port driver checks each simple declaration five times and
reports the counters of its fastest run. The projection driver expands the
three compressed G7 certificates under `target/g7/census-final`, resolves slot
names from the export and counts delta and iota rows by constant. The limit
step builds the snapshot patch against b4f87b8. Its two workers stop at
500,000 and four million live rows. Each summary includes the stack, sampled
memory, rule histogram and comparison with the port's unfolded constants.
Time, memory and symbolized stack frames can vary across builds.

The AIR step runs the ten original indices with reference replay, core checks
and the K constraint debugger. The proof step performs two real unsplit K
proofs. It uses the G7 certificate for 3679 and the first census's 3949 from
`target/census/pass1/certs`. It writes scope limits, certificate hashes and
GNU time measurements alongside the proof and verification results. The G4
step runs the strict verifier against the two retained proof files and three
openings referenced by the judgment-split publication records.

The collectors can also summarize an existing run. For example, to reproduce
the projection comparison and the three retained strict-output hashes from
the original intermediate files, run

```sh
python3 docs/reports/init-row-census/g7/collect.py projection \
  docs/reports/init-row-census/g7/port-steps.ndjson target/g7/histograms
python3 docs/reports/init-row-census/g7/collect.py openings target/g7/retained
```

To regenerate production keys at two revisions, run

```sh
KEY_REVISION=f543221 docs/reports/init-row-census/g7/reproduce.sh keys target/g7/keys-before
docs/reports/init-row-census/g7/reproduce.sh keys target/g7/keys-after
for key in K L J0 J; do
  for kind in pk vk; do
    cmp "target/g7/keys-before/$key.$kind" "target/g7/keys-after/$key.$kind" || exit 1
  done
done
```

## Count-only diagnostic and acceptance

The exported count fixture runs the same simple admission with provider ranks,
judgment caches, nested rollback and scope validation. It counts retained
rules and adds the distinct constructor-parent and digest openings from the
materializer. It emits a histogram without a replayable certificate.

```sh
cargo build --release --locked --offline -p vlean-coverage --features census-metrics
systemd-run --scope -q -p MemoryMax=9500000000 -p MemorySwapMax=0 -p RuntimeMaxSec=600 \
  /usr/bin/time -v target/release/vlean-coverage --count-simple \
  target/c3-native-init.ndjson 48690 target/g7/count-manifest.ndjson
```

The acceptance script includes the five comparison-order unit tests, the six
exact replay pins, the entire 48690 histogram and both forecast checks. Run
`docs/reports/init-row-census/g7/acceptance.sh`. Its export-dependent Rust
tests can also be selected with
`cargo test --release --locked --offline -p vlean-coverage --test g7 -- --ignored --test-threads=1`.
