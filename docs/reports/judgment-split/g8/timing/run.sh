#!/usr/bin/env bash
# Call at the repo root with a new output directory on disk.
set -euo pipefail
out=$(realpath -m "${1:?fresh output directory}")
timing="$PWD/docs/reports/judgment-split/g8/timing"
mkdir "$out"
mkdir "$out/src" "$out/tmp"
export TMPDIR="$out/tmp" CARGO_TARGET_DIR="$PWD/target/g8/build"
export CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_BUILD_JOBS=4
# Use the G8 closing sources with two example-only tracing dependencies in the
# diagnostic copy. Cargo resolves the same pinned backend in offline mode.
git archive cd5c488 | tar -x -C "$out/src"
cp "$timing/k_timing.rs" "$out/src/crates/vlean-plan/examples/k_timing.rs"
sed -i '/^\[dev-dependencies\]$/a tracing.workspace = true\ntracing-subscriber = "0.3"' "$out/src/crates/vlean-plan/Cargo.toml"
systemd-run --scope -q -p MemoryMax=6G -p MemorySwapMax=0 -p RuntimeMaxSec=900 \
    cargo build --offline --release --manifest-path "$out/src/Cargo.toml" -p vlean-plan --example k_timing >"$out/build.log" 2>&1
zstd -dc target/g7/census-final/pass1/certs/0.bin.zst >"$out/0.bin"
for pass in 1 2; do
    for unit in 0 3679 3949; do
        case "$unit" in
            0) cert="$out/0.bin"; cells=306852; memory=10240 ;;
            3679) cert=target/g7/closing/3679.bin; cells=30210046; memory=10240 ;;
            3949) cert=target/g7/closing/3949.bin; cells=130460776; memory=20480 ;;
        esac
        systemd-run --scope -q -p "MemoryMax=${memory}M" -p MemorySwapMax=0 -p RuntimeMaxSec=240 \
            env RAYON_NUM_THREADS=16 python3 "$timing/launch.py" "$CARGO_TARGET_DIR/release/examples/k_timing" \
            "$cert" "$cells" "$out/$unit-$pass.json" "$unit" "$pass"
    done
done
