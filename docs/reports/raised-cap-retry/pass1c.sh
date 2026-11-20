#!/bin/sh
# Pass 1c: the capped units passes 1a and 1b did not reach, with a 20 s wall cap (pass 1b was stopped
# after 87 units because its 30 s wall cap took most worker time; no unit succeeded after 18 s in 1b).
cd /root/vlean
exec /usr/bin/time -f "%e s wall, %M KiB max RSS (supervisor)" \
  systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=20G -p MemorySwapMax=0 \
  target/release/vlean-coverage target/c3-native-init.ndjson target/s3/pass1c \
  --indices target/s3/pass1c-indices.json --delegated-memory \
  --max-rows 300000 --seconds 20 --private-mib 1200 --working-set-mib 19456 --jobs 15
