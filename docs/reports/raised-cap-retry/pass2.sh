#!/bin/sh
# Pass 2 (shortened after the change of priorities): the 16 units still capped after pass 1
# with the most transitive strict dependents at the time of selection, at high caps to learn
# their size. Ran alongside pass 1c with two workers; stopped at the one-hour deadline if needed.
cd /root/vlean
exec /usr/bin/time -f "%e s wall, %M KiB max RSS (supervisor)" \
  systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=12G -p MemorySwapMax=0 \
  target/release/vlean-coverage target/c3-native-init.ndjson target/s3/pass2 \
  --indices target/s3/pass2-indices.json --delegated-memory \
  --max-rows 3000000 --seconds 300 --private-mib 5500 --working-set-mib 12000 --jobs 2
