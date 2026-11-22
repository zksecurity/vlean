#!/bin/sh
# usage: consumers.sh PASSDIR N THREADS MIB MAXBYTES
cd /root/vlean
d=$1; n=$2
for k in $(seq 0 $((n-1))); do
  CENSUS_THREADS=$3 systemd-run --scope -q -p MemoryMax=1G -p MemorySwapMax=0 -p RuntimeMaxSec=10800 \
    python3 target/census/scripts/consume.py $d/certs $d/costs.ndjson --until-file $d/DONE \
    --memory-mib $4 --max-bytes $5 --shard $k/$n >> $d/consume-$k.out 2>&1 &
done
wait
