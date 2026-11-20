#!/bin/sh
# Certificate keep-scan for the redundancy census: the ten largest successful units across the
# raised-cap S1 probe and passes 1a, 1b, 1c, 2 and 2b (selected after pass 1c ended).
cd /root/vlean
exec /usr/bin/time -f "%e s wall, %M KiB max RSS (supervisor)" \
  systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=18G -p MemorySwapMax=0 \
  target/release/vlean-coverage target/c3-native-init.ndjson target/s3/keep2 \
  --indices target/s3/keep2-indices.json --delegated-memory --keep target/s3/certs2 \
  --max-rows 1000000 --seconds 400 --private-mib 2600 --working-set-mib 18000 --jobs 10
