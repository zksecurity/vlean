#!/usr/bin/env bash
# Run at the repository root: reproduce.sh STEP NEW_OUTPUT_DIRECTORY
set -euo pipefail
step=${1:?step}; out=$(realpath -m "${2:?new output directory}")
root=$(git rev-parse --show-toplevel)
cd "$root"
g7="$root/docs/reports/init-row-census/g7"
export_path="$root/target/c3-native-init.ndjson"
mkdir "$out"
mkdir "$out/tmp"
export TMPDIR="$out/tmp"
export CARGO_TARGET_DIR="$root/target"
export CARGO_BUILD_JOBS=4
bounded() {
    local memory=$1 seconds=$2
    shift 2
    systemd-run --scope -q -p "MemoryMax=${memory}M" -p MemorySwapMax=0 -p "RuntimeMaxSec=$seconds" "$@"
}
archive() {
    export CARGO_TARGET_DIR="$out/build"
    mkdir "$out/src"
    git archive "$1" | tar -xf - -C "$out/src"
}
example() {
    bounded 6144 1800 cargo build --manifest-path "$out/src/Cargo.toml" --locked --offline --release -p "$1" --example "$2"
}
cert() {
    local unit=$1 census=$2
    local files=("$census"/pass*/certs/"$unit".bin.zst)
    zstd -dc "${files[-1]}"
}
case "$step" in
port|projection)
    archive 9d6f0aa
    patch -s -d "$out/src" -p1 -i "$g7/port-instrumentation.patch"
    if [[ $step == port ]]; then
        cp "$g7/port-steps.rs" "$out/src/crates/vlean-trace/examples/"
        example vlean-trace port-steps
        # The driver expects increasing indices per invocation.
        for batch in '3657 3679 3999 4006 4055 4213 4280 4400 4411 4414 7993 21384 22756 25284 26605 29510 29513 42535' '6476 48690'; do
            read -r -a indices <<<"$batch"
            bounded 4096 900 "$CARGO_TARGET_DIR/release/examples/port-steps" "$export_path" "${indices[@]}"
        done >"$out/port-steps.ndjson"
    else
        cp "$g7/row-anomaly.rs" "$out/src/crates/vlean-trace/examples/"
        example vlean-trace row-anomaly
        for i in 3657 3679 4055; do
            cert "$i" target/g7/census-final >"$out/$i.bin"
            bounded 4096 600 "$CARGO_TARGET_DIR/release/examples/row-anomaly" "$out/$i.bin" "$export_path" "$out/$i.json" 10000
        done
        python3 "$g7/collect.py" projection "$g7/port-steps.ndjson" "$out" >"$out/projection-check.json"
    fi
    ;;
limit)
    archive b4f87b8
    patch -s -d "$out/src" -p1 -i "$g7/limit-profile.patch"
    # A separate binary name keeps the ordinary census worker usable.
    cat >>"$out/src/crates/vlean-coverage/Cargo.toml" <<'TOML'

[[bin]]
name = "g7-limit-worker"
path = "src/main.rs"
TOML
    bounded 6144 1800 cargo build --manifest-path "$out/src/Cargo.toml" --locked --offline --release \
        -p vlean-coverage --bin g7-limit-worker --features census-metrics
    echo '[48690]' >"$out/index.json"
    for cap in 500000 4000000; do
        systemd-run --scope -q -p Delegate=memory -p MemoryMax=11200M -p MemorySwapMax=0 -p RuntimeMaxSec=600 \
            env VLEAN_COVERAGE_BINARY="$CARGO_TARGET_DIR/release/g7-limit-worker" python3 scripts/coverage.py \
            "$export_path" "$out/$cap" --indices "$out/index.json" --private-mib 9500 --max-rows "$cap" \
            --seconds 480 --jobs 1 --delegated-memory --unit-peak 2>"$out/$cap.err"
    done
    python3 "$g7/collect.py" limits "$g7/port-steps.ndjson" "$out" >"$out/limit-48690.json"
    ;;
air)
    bounded 6144 1800 cargo build --locked --offline --release -p vlean-coverage --features census-metrics
    echo '[0,1,2,210,2715,3657,3679,4055,22756,26605]' >"$out/indices.json"
    systemd-run --scope -q -p Delegate=memory -p MemoryMax=10240M -p MemorySwapMax=0 -p RuntimeMaxSec=900 \
        python3 scripts/coverage.py "$export_path" "$out/scan" --indices "$out/indices.json" --jobs 1 \
        --private-mib 6144 --max-rows 2097152 --seconds 240 --air --keep "$out/certs" --delegated-memory --unit-peak
    cp "$out/scan/units.ndjson" "$out/air.ndjson"
    ;;
proofs)
    bounded 6144 1800 cargo build --locked --offline --release -p vlean-plan --example census_prove
    cert 3679 target/g7/census-final >"$out/3679.bin"
    cert 3949 target/census >"$out/3949.bin"
    for i in 3679 3949; do
        cap=10240; stem=proof-3679
        if [[ $i == 3949 ]]; then cap=20480; stem=calibration; fi
        bounded "$cap" 900 env RAYON_NUM_THREADS=16 /usr/bin/time -v -o "$out/$stem.time" \
            target/release/examples/census_prove "$out/$i.bin" >"$out/$stem.json"
    done
    python3 "$g7/collect.py" proofs "$out" "$out/3679.bin" "$out/3949.bin" >"$out/proofs.json"
    ;;
g4)
    bounded 6144 1800 cargo build --locked --offline --release -p vlean-verify
    bounded 10240 900 python3 "$g7/collect.py" openings "$out" --verify >"$out/g4-verifications.json"
    ;;
keys)
    archive "${KEY_REVISION:-HEAD}"
    cp "$g7/key-bytes.rs" "$out/src/crates/vlean-join/examples/g7-key-bytes.rs"
    example vlean-join g7-key-bytes
    bounded 6144 900 "$CARGO_TARGET_DIR/release/examples/g7-key-bytes" "$out"
    ;;
*) echo "steps: port projection limit air proofs g4 keys" >&2; exit 2 ;;
esac
