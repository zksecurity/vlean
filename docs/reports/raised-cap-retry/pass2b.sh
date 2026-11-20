#!/bin/sh
# Pass 2b: started when pass 2 ended, on the eight still-capped retried units with the most declarations
# lost only because of them (blockers.py on the records so far), 240 s wall cap, alongside pass 1c.
# Stopped at the one-hour deadline if still running.
cd /root/vlean
exec /usr/bin/time -f "%e s wall, %M KiB max RSS (supervisor)" \
  systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=12G -p MemorySwapMax=0 \
  target/release/vlean-coverage target/c3-native-init.ndjson target/s3/pass2b \
  --indices target/s3/pass2b-indices.json --delegated-memory \
  --max-rows 3000000 --seconds 240 --private-mib 5500 --working-set-mib 12000 --jobs 2
