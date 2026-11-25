#!/bin/bash
set -euo pipefail
run=${1:?fresh output directory}
cert=${2:-${VLEAN_INPUTS:-/root/vlean/target}/g7/closing/3679.bin}
mkdir "$run"
b=${VLEAN_BIN:-$PWD/target/release}
export RAYON_NUM_THREADS=16
export GLIBC_TUNABLES=${GLIBC_TUNABLES-glibc.malloc.hugetlb=1}
systemd-run --scope -q -p MemoryMax=10240M -p MemorySwapMax=0 /usr/bin/time -f '%e %M %U %S' -o "$run/unit.time" timeout -k 5 590 "$b/examples/census_prove" "$cert" >"$run/unit.json"
