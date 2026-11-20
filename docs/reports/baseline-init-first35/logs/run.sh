#!/bin/bash
cd /root/vlean; B=target/baseline
date +%s.%N > $B/logs/run.start
systemd-run --scope -q --unit=vlean-baseline-run -p MemoryMax=24G -p MemorySwapMax=0 /usr/bin/time -o $B/logs/run.time -f "%e %M %U %S" $B/bin/vlean-plan run target/c3-native-init.ndjson $B/run 2> $B/logs/run.stderr | python3 -u $B/logs/stamp.py > $B/logs/run.ndjson
echo "rc=${PIPESTATUS[0]}" > $B/logs/run.rc
date +%s.%N > $B/logs/run.end
