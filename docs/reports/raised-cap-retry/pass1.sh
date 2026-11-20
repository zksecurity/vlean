#!/bin/sh
# Pass 1a: every unit capped in the combined S1 records, at caps that match what one batch can prove.
# Stopped with SIGINT after 180 units (371.5 s) because it was on course to take over two hours.
cd /root/vlean
exec /usr/bin/time -f "%e s wall, %M KiB max RSS (supervisor)" \
  systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=20G -p MemorySwapMax=0 \
  target/release/vlean-coverage target/c3-native-init.ndjson target/s3/pass1 \
  --indices target/s3/capped-indices.json --delegated-memory \
  --max-rows 300000 --seconds 60 --private-mib 1536 --working-set-mib 19456 --jobs 16
