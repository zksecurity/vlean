#!/usr/bin/env bash
# Set up GPU proving on a fresh machine: Ubuntu 24.04 or newer on x86-64, an NVIDIA driver of version 580 or newer, and
# root or sudo. Everything but Ubuntu's packages and Rust goes to this checkout and to ~/vlean-gpu:
#
#   git clone https://github.com/zksecurity/vlean && vlean/scripts/gpu/setup.sh
#
# It ends with a small proof from end to end. Run it again to go on after a failure, or after an update of the checkout.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
install=$HOME/vlean-gpu
cuda=$install/cuda
library=$install/Mathlib.vlean

say() { printf '\n== %s\n' "$*"; }
fail() { echo "error: $*" >&2; exit 1; }

# NVIDIA's archives of the CUDA 13.3.0 compiler and runtime, from redistrib_13.3.0.json.
cuda_archives='
93b098bda4a562ebf3541523ce82adc43f106a81dcf28bcbf8f0d8e093d1c66f  cuda_nvcc/linux-x86_64/cuda_nvcc-linux-x86_64-13.3.33-archive.tar.xz
4755d36d24c6ef7697a2d3e1dbb23c4562c9c0d97d48390d4cbd8ab32dec5b5f  cuda_crt/linux-x86_64/cuda_crt-linux-x86_64-13.3.33-archive.tar.xz
1e59c4888267d27ba1a9bd0f3669a6439db1334a96e754cd9013c7c73e18dc9d  cuda_cudart/linux-x86_64/cuda_cudart-linux-x86_64-13.3.29-archive.tar.xz
fc9c1fd5844e44c0e5eeb051378c1b13cf0e3bb3fe4966d5103c38885424f802  libnvvm/linux-x86_64/libnvvm-linux-x86_64-13.3.33-archive.tar.xz
67746da12f16229ac4ebde78ce7895e42b069d1d3e2ae2d2d25f90bc43679d68  cccl/linux-x86_64/cccl-linux-x86_64-13.3.3.3.1-archive.tar.xz
6c362578a8de750d28ae52efe5b3d2927983584293a9be24d40893e0f6ed73dd  libnvptxcompiler/linux-x86_64/libnvptxcompiler-linux-x86_64-13.3.33-archive.tar.xz
'
library_sha256=824c86f34648309ad05ba443fb106603aa1e1b51bc412aecf544efe8258cec60

say "Checking the machine"
[ "$(uname -m)" = x86_64 ] || fail "expected x86-64"
python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))' || fail "expected Python 3.11 or newer, as in Ubuntu 24.04"
command -v nvidia-smi > /dev/null || fail "nvidia-smi is missing. Install the NVIDIA driver, version 580 or newer"
nvidia-smi --query-gpu=name,memory.total,driver_version,compute_cap --format=csv
driver=$(nvidia-smi --id=0 --query-gpu=driver_version --format=csv,noheader)
[ "${driver%%.*}" -ge 580 ] || fail "driver $driver is older than 580"

say "Installing packages"
sudo=
[ "$(id -u)" = 0 ] || sudo=sudo
$sudo apt-get update -q
$sudo env DEBIAN_FRONTEND=noninteractive apt-get install -qy build-essential ca-certificates curl git git-lfs libjemalloc2 xz-utils

say "Installing the CUDA compiler"
mkdir -p "$install"
if [ ! -e "$cuda/complete" ]; then
    rm -rf "$cuda.partial"
    mkdir -p "$cuda.partial"
    while read -r sha256 path; do
        [ -n "$sha256" ] || continue
        archive=$install/$(basename "$path")
        curl -sSf --retry 5 -o "$archive" "https://developer.download.nvidia.com/compute/cuda/redist/$path"
        echo "$sha256  $archive" | sha256sum -c -
        tar -xJf "$archive" -C "$cuda.partial" --strip-components=1
        rm "$archive"
    done <<< "$cuda_archives"
    touch "$cuda.partial/complete"
    rm -rf "$cuda"
    mv "$cuda.partial" "$cuda"
fi

say "Building"
command -v rustup > /dev/null || [ -x "$HOME/.cargo/bin/rustup" ] ||
    curl -sSf --retry 5 https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none
export PATH=$HOME/.cargo/bin:$cuda/bin:$PATH
cd "$root"
# Two calls, because cargo would give the CUDA features to the first one's programs.
cargo build --release --locked -p vlean-cli -p vlean-record -p vlean-gpu-plan
# The driver's library need not be there for linking.
CUDA_LIB_DIR=$cuda/lib LIBRARY_PATH=$cuda/lib/stubs \
    cargo build --release --locked -p vlean-cuda-worker --features cuda-recursion

say "Unpacking the proof of Mathlib"
if ! echo "$library_sha256  $library" | sha256sum --status -c - 2> /dev/null; then
    # This downloads the file, or passes it on if the checkout has it.
    git lfs smudge < examples/mathlib/Mathlib.vlean.gz | gzip -dc > "$library.partial"
    echo "$library_sha256  $library.partial" | sha256sum -c -
    mv "$library.partial" "$library"
fi
ln -sfn /usr/lib/x86_64-linux-gnu/libjemalloc.so.2 "$install/libjemalloc.so.2"
ln -sfn "$root/scripts/gpu/prove.py" "$install/prove"
"$install/prove" --ready

say "Proving a small example on top of Mathlib"
example=$install/example
rm -rf "$example"
mkdir "$example"
export=$root/tests/lean/PhaseA.ndjson
vlean=$root/target/release/vlean
time "$install/prove" "$export" --initial "$library" --work-dir "$example/work" -o "$example/extension.vlean"
address=$("$vlean" hash polyId --export "$export")
"$vlean" open "$example/extension.vlean" polyId --base "$library" -o "$example/polyId.vclaim"
"$vlean" verify "$example/polyId.vclaim" --address "$address" --no-axioms --initial "$library" | tail -n 3
rm -rf "$example"

say "Ready"
