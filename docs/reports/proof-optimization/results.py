"""Summarize a completed phase.sh, unit.sh or prove.sh directory."""

import json
import sys
from pathlib import Path


def timing(path):
    wall, peak, *_ = path.read_text().split()
    return float(wall), int(peak)


for arg in sys.argv[1:]:
    run = Path(arg)
    if (run / "plan.time").exists():
        stages = [timing(run / f"{name}.time") for name in ("plan", "run", "verify")]
        result = {"pipeline_s": round(sum(t for t, _ in stages), 2),
                  "peak_kib": max(peak for _, peak in stages)}
    else:
        proof = run / "proof" if (run / "record.time").exists() else run
        wall, peak = timing(proof / "unit.time")
        result = {"unit_s": wall, "peak_kib": peak,
                  "trace_s": json.loads((proof / "unit.json").read_text())["trace_seconds"]}
        if proof != run:
            result["record_s"], result["record_peak_kib"] = timing(run / "record.time")
    print(run, json.dumps(result))
