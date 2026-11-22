#!/usr/bin/env python3
"""Time the G7 largest 30 units, retaining earlier G7 measurements by name."""
import json
import os
from pathlib import Path
import subprocess
import gzip

HERE = Path(__file__).resolve().parent
DATA = HERE / "g7"
HARNESS = HERE.parent / "judgment-split/native-kernel-timing/KernelTime.lean"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"


def main():
    summary = json.loads((DATA / "summary.json").read_text())
    with (DATA / "diagnosis.ndjson").open() as f:
        diagnosed = {r["index"] for r in map(json.loads, f)}
    wanted = set(summary["top30"]) | set(summary["top30_by_rows"]) | diagnosed
    with gzip.open(DATA / "units.ndjson.gz", "rt") as f:
        names = {r["index"]:r["name"] for r in map(json.loads, f) if r["index"] in wanted}
    dest = DATA / "native.ndjson"
    measured = {r["index"]:r["name"] for r in map(json.loads, dest.read_text().splitlines()) if r.get("ok")}
    env = dict(os.environ, PATH=str(LEAN.parent)+":"+os.environ["PATH"])
    with dest.open("a") as out:
        for i,name in names.items():
            if measured.get(i)==name:
                continue
            p = subprocess.run(["systemd-run","--scope","-q","-p","MemoryMax=2800M",
                                "-p","MemorySwapMax=0","-p","RuntimeMaxSec=120",
                                LEAN,"--run",HARNESS,"7",name],check=True,env=env,
                               text=True,stdout=subprocess.PIPE)
            result = json.loads(p.stdout)
            assert result["name"] == name
            if not result.get("ok"):
                raise ValueError(f"native timing failed for {i} ({name}): {result}")
            out.write(json.dumps(dict(index=i,**result),ensure_ascii=False,separators=(",",":"))+"\n")
            out.flush()


if __name__ == "__main__":
    main()
