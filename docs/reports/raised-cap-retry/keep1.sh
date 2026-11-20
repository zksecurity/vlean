#!/bin/sh
# Certificate keep-scan for the redundancy census: the units of simulated batches 130 and 152
# (pack.py on the S1 records) and six typical-size units (p50, p90, p99 of S1 ok rule rows).
cd /root/vlean
exec /usr/bin/time -f "%e s wall, %M KiB max RSS (supervisor)" \
  systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=4G -p MemorySwapMax=0 \
  target/release/vlean-coverage target/c3-native-init.ndjson target/s3/keep1 \
  --indices target/s3/keep1-indices.json --delegated-memory --keep target/s3/certs \
  --max-rows 300000 --seconds 60 --private-mib 1200 --working-set-mib 3500 --jobs 1
