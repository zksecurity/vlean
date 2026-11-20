#!/bin/sh
# Pass 1b: the capped units pass 1a did not reach (pass 1a was stopped after 180 units because
# its 60 s wall cap made it overrun), with a 30 s wall cap and 15 workers.
# Stopped with SIGINT after 87 units (108.6 s) to lower the wall cap to 20 s (pass 1c).
cd /root/vlean
exec /usr/bin/time -f "%e s wall, %M KiB max RSS (supervisor)" \
  systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=20G -p MemorySwapMax=0 \
  target/release/vlean-coverage target/c3-native-init.ndjson target/s3/pass1b \
  --indices target/s3/pass1b-indices.json --delegated-memory \
  --max-rows 300000 --seconds 30 --private-mib 1200 --working-set-mib 19456 --jobs 15
