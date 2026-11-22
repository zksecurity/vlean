#!/usr/bin/env bash
# From the repository root. Run sequentially so that all jobs share this budget.
set -euo pipefail
scope=(systemd-run --scope -q -p MemoryMax=12000000000 -p MemorySwapMax=0 -p RuntimeMaxSec=3600)
"${scope[@]}" cargo test --release --locked --offline -p vlean-trace --lib kernel_order_tests
"${scope[@]}" cargo test --release --locked --offline -p vlean-coverage --test g7 -- --ignored --test-threads=1
"${scope[@]}" python3 scripts/judgment-split-demo.py --count-strict --check
"${scope[@]}" python3 scripts/judgment-split-demo.py --calibrate-g4 --check
