#!/bin/bash
# samples: unix_time cpu_busy_pct mem_available_mib disk_avail_kib worker_scope_mem_bytes
out=$1
read -r _ a b c d e f g h _ < /proc/stat; pt=$((a+b+c+d+e+f+g+h)); pi=$((d+e))
while true; do
  sleep 2
  read -r _ a b c d e f g h _ < /proc/stat; t=$((a+b+c+d+e+f+g+h)); i=$((d+e))
  busy=$(( (100*((t-pt)-(i-pi)))/((t-pt)>0?(t-pt):1) )); pt=$t; pi=$i
  av=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)
  dk=$(df --output=avail /root | tail -1)
  wm=0; for f in /sys/fs/cgroup/system.slice/run-*.scope/memory.current; do [ -f "$f" ] && wm=$((wm+$(cat $f))); done
  echo "$(date +%s.%N | cut -c1-14) $busy $av $dk $wm" >> "$out"
done
