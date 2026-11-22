#!/bin/sh
# Pass 1: every first-pass capped unit plus the first-pass samples, at the G4 raised caps.
cd /root/vlean
/usr/bin/time -o target/census/pass1/scope.time -f "%M %e" systemd-run --scope -q -p MemoryMax=14G -p MemorySwapMax=0 -p Delegate=memory -p RuntimeMaxSec=9000 \
  python3 scripts/coverage.py target/c3-native-init.ndjson target/census/pass1/scan \
  --indices target/census/pass1.json --keep target/census/pass1/certs \
  --max-rows 2097152 --private-mib 3072 --seconds 240 --jobs 6 --working-set-mib 20480 --delegated-memory \
  > target/census/pass1/record.log 2>&1
echo $? > target/census/pass1/DONE
