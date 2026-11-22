# Reproducing the machine estimate

The plan-only survey reads the G7 retained certificates in descending row order.
It uses 150,000 rows and 10,240 MiB as hard limits for each resulting piece,
with five minutes per unit and 45 minutes overall. Use a fresh scratch directory
at `target/g8/survey`. The summary and machine tables can also be recomputed
directly from the checked-in artifacts. The original survey was interrupted
after eight complete results, during unit 53461. The resumed run used a fresh
log directory, charged 840 seconds against the total and 50 seconds against
that unit, and kept both earlier outputs. The command was
`survey.py --resume-dir target/g8/survey-resumed --prior-seconds 840 --interrupted-unit 53461 --prior-unit-seconds 50`.

```bash
export CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_BUILD_JOBS=4
export CARGO_TARGET_DIR="$PWD/target/g8/build" TMPDIR="$PWD/target/g8/tmp"
mkdir -p "$TMPDIR"
systemd-run --scope -q -p MemoryMax=7G -p MemorySwapMax=0 \
  cargo build --release --locked --offline -p vlean-plan --bin vlean-plan
d=docs/reports/judgment-split/g8
python3 "$d/survey.py"
python3 "$d/survey_table.py"
python3 "$d/machines.py"
python3 "$d/audit.py" 4411 48690
```

For the full 48690 recording, build the metrics-enabled G7 coverage worker.
The output and keep paths must be fresh. The scope delegates memory accounting
to a single coverage manager, which runs the port, emits just the selected
witness and replays it against the importer.

```bash
systemd-run --scope -q -p MemoryMax=7G -p MemorySwapMax=0 \
  cargo build --release --locked --offline -p vlean-coverage --features census-metrics
printf '[48690]\n' >target/g8/48690-index.json
systemd-run --scope -q -p Delegate=memory -p MemoryMax=24G -p MemorySwapMax=0 \
  env VLEAN_COVERAGE_BINARY="$CARGO_TARGET_DIR/release/vlean-coverage" \
  python3 scripts/coverage.py target/c3-native-init.ndjson target/g8/fresh-scan \
  --indices target/g8/48690-index.json --jobs 1 --working-set-mib 24576 \
  --private-mib 22528 --max-rows 16777216 --seconds 900 \
  --keep target/g8/fresh-witness --delegated-memory --unit-peak
systemd-run --scope -q -p MemoryMax=24G -p MemorySwapMax=0 \
  "$CARGO_TARGET_DIR/release/vlean-plan" cut-recorded \
  target/g8/fresh-witness/48690.bin 250000 10240 \
  target/c3-native-init.ndjson 48690 target/g8/fresh-plan >target/g8/fresh-plan.json
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 \
  "$CARGO_TARGET_DIR/release/vlean-refcheck" target/g8/fresh-plan/pieces/*.bin
```

### Historical 4411 proof reproduction

Use the pinned Init export at `target/c3-native-init.ndjson` and the G7 recording for unit 4411. All run directories below must be new. The machine runs one recorder, cutter, or proof worker at a time. The outer cutter may retain the full certificate and replay graph. Each actual K, Link, and Join worker gets a separate 10,240 MiB swap-free scope.

```bash
export CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_BUILD_JOBS=4
export CARGO_TARGET_DIR="$PWD/target/g8/build" TMPDIR="$PWD/target/g8/tmp"
mkdir -p "$TMPDIR"
systemd-run --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  cargo build --release --locked --offline -p vlean-plan --bin vlean-plan
bin="$CARGO_TARGET_DIR/release/vlean-plan"
unit=4411
cert="$PWD/target/g8/4411.bin"
zstd -dc target/g7/census-final/pass2/certs/4411.bin.zst > "$cert"
run="$PWD/target/g8/repro-4411"
systemd-run --scope -q -p MemoryMax=22G -p MemorySwapMax=0 \
  env RAYON_NUM_THREADS=8 "$bin" cut-recorded "$cert" 250000 10240 \
  target/c3-native-init.ndjson "$unit" "$run" > "$run-cut.json"
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 \
  env RAYON_NUM_THREADS=8 "$bin" run target/c3-native-init.ndjson "$run" > "$run.log"
python3 docs/reports/judgment-split/g8/verify.py "$unit" "$run" conditional
```

Omit the export, unit, and run directory after the two budget arguments for a plan-only measurement. It prints the replayed piece costs and source export digest. A dash in the certificate position reads raw bincode from standard input. The optional `VLEAN_CUT_TARGET_ROWS` sets the initial group size. `VLEAN_CUT_TARGET_MIB` requests further subdivision below the hard memory budget. A single remaining candidate can exceed the preferred target only if it still fits the hard budget. Every accepted group must still pass both budget checks. The publication form writes the checked bincode pieces into the run directory. Keep those files together with the plan to resume the proof workers.

The discharge driver takes the missing dependencies from the archived closure estimate, extends the retained G4 publication in strict mode, then rearranges its declaration leaves into exactly the recorded import tree. A final Replace composes the transition from empty. The native strict verifier independently checks the declaration-only after tree.

```bash
python3 docs/reports/judgment-split/g8/discharge.py "$unit" "$run"
python3 docs/reports/judgment-split/g8/verify.py "$unit" "$(dirname "$run")/$unit-closure/closed" closed
```

For a lower bound on the planner's per-K cell model on a fixed recording, run
`vlean-plan cut-floor CERT.bin` in the cutter scope. It measures admission, a row selected by structural subtree weight, and up to
eight rows ranked by distinct mandatory rule and expression descendants. The
cardinality sketch is only a shortlist. Each selected cone is counted exactly. Traversal stops at every eligible judgment kind. The
bound counts the fixed range table, the mandatory rule rows, and the expression
store retained by the cutter. Each contributing AIR rounds its height to the
next power of two. The largest sampled count is a lower bound even when
another row has a larger structural cone. The conversion to MiB uses the same
1,700 MiB plus 112 bytes per padded cell as plan preflight.

To measure both whole layouts, prepare a separate diagnostic source copy. This
binary only counts dimensions. Production workers use the ordinary checkout.

```bash
sizing=docs/reports/judgment-split/g8/sizing
src=target/g8/new-layout-src
python3 "$sizing/prepare.py" "$src"
systemd-run --scope -q -p MemoryMax=7G -p MemorySwapMax=0 \
  cargo build --manifest-path "$src/Cargo.toml" --release --locked --offline -p vlean-plan --example g8_size
for cert in target/g8/4411.bin target/g8/48690-recorded/48690.bin; do
  systemd-run --scope -q -p MemoryMax=22G -p MemorySwapMax=0 \
    "$CARGO_TARGET_DIR/release/examples/g8_size" "$cert"
done
```
