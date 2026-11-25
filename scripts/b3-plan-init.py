#!/usr/bin/env python3
"""Reproduce the Init dry runs from saved unit measurements and legacy packing ranges.

Set VLEAN_PLAN_WORKERS=1 for serial planning or a higher count to cap the worker
pools. Worker count does not change the layout. The historical runs use
--chunk-rows 0.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
target = root / "target"
export = target / "c3-native-init.ndjson"
work = target / "b3"
work.mkdir(exist_ok=True)
scans = [
    "coverage-final",
    "coverage-benchmark-2/init",
    "coverage-benchmark-2/init-raised",
    "coverage-benchmark-2/init-raised-sample",
    "step5-final-sample",
    "step9/final-sample600",
    *(f"step9/raised200-{i}" for i in range(5)),
    "step9/final-init",
    *(f"step9/raised200-{i}" for i in range(5, 8)),
]
records = [target / scan / "units.ndjson" for scan in scans]
flags = [a for path in records for a in ("--coverage", str(path))]
def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()

report = {"export_sha256": sha(export), "coverage": [
    {"path": str(p.relative_to(root)), "sha256": sha(p)} for p in records
], "dry_runs": []}
for rows, memory in [(32, 2048), (128, 4096)]:
    for mode in ["strict", "assume"]:
        label = f"{mode}{rows}"
        timing = work / f"{label}.timing"
        cmd = ["systemd-run", "--scope", "-q", "-p", "MemoryMax=10G", "-p",
               "MemorySwapMax=0", "env", "RAYON_NUM_THREADS=8", "/usr/bin/time",
               "-o", str(timing), "-f", "%e %M", str(target / "release/vlean-plan"),
               "plan", str(export), str(work / label), f"--{mode}", "--rows",
               str(rows), "--memory-mib", str(memory), "--chunk-rows", "0", *flags]
        output = subprocess.check_output(cmd, cwd=root, timeout=1700)
        result = json.loads(output)
        elapsed, kib = timing.read_text().split()
        result.update(mode=mode, seconds=float(elapsed), peak_rss_kib=int(kib))
        report["dry_runs"].append(result)
        print(label, result["batches"], "batches", file=sys.stderr)
print(json.dumps(report, indent=2))
