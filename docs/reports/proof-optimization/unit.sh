#!/bin/bash
set -euo pipefail
run=${1:?fresh output directory}
mkdir "$run"
b=${VLEAN_BIN:-$PWD/target/release}
inputs=${VLEAN_INPUTS:-/root/vlean/target}
export RAYON_NUM_THREADS=16
export GLIBC_TUNABLES=${GLIBC_TUNABLES-glibc.malloc.hugetlb=1}
name='_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₃._proof_5'
/usr/bin/time -f '%e %M %U %S' -o "$run/record.time" timeout -k 5 590 "$b/vlean-certify" "$inputs/c3-native-init.ndjson" "$run/3679.bin" --bincode --export "$name"
echo "04006c610d370a223daaaa3f1863380cec316ef234f6cf65f718937f9c8d04b5  $run/3679.bin" | sha256sum -c -
bash "$(dirname "$0")/prove.sh" "$run/proof" "$run/3679.bin"
