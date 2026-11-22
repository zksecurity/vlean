### Reproducing a focused cut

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

Omit the export, unit, and run directory after the two budget arguments for a plan-only measurement. It prints the replayed piece costs and source export digest. A dash in the certificate position reads raw bincode from standard input. The optional `VLEAN_CUT_TARGET_ROWS` sets the initial group size. Every accepted group must still pass both budget checks. The publication form writes the checked bincode pieces into the run directory. Keep those files together with the plan to resume the proof workers.

The discharge driver takes the missing dependencies from the archived closure estimate, extends the retained G4 publication in strict mode, then rearranges its declaration leaves into exactly the recorded import tree. A final Replace composes the transition from empty. The native strict verifier independently checks the declaration-only after tree.

```bash
python3 docs/reports/judgment-split/g8/discharge.py "$unit" "$run"
python3 docs/reports/judgment-split/g8/verify.py "$unit" "$(dirname "$run")/$unit-closure/closed" closed
```
