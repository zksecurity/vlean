"""Replay the five selected Init plans and authenticate their published worker artifacts."""

import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys


ROOT = Path("target/b4")
PLANNER = ROOT / "final-bin/vlean-plan"
SCOPE = ["systemd-run", "--scope", "-q", "-p", "MemoryMax=10G", "-p", "MemorySwapMax=0"]


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text())


def execute(argv):
    subprocess.run(["free", "-h"], check=True, stdout=subprocess.DEVNULL)
    result = subprocess.run(argv, text=True, check=True, stdout=subprocess.PIPE, timeout=1500)
    return json.loads(result.stdout)


def replay(dest):
    report = read(Path("docs/reports/b4-demos.json"))
    dest.mkdir()
    records = {"planner_sha256_before": digest(PLANNER), "plan_replay": [], "worker_replay": []}
    for library, pub in report["publications"].items():
        if "plan_command" not in pub:
            continue
        directory = dest / library
        original = ROOT / library
        args = shlex.split(pub["plan_command"])
        args[args.index("target/release/vlean-plan")] = str(PLANNER)
        args[args.index(str(original))] = str(directory)
        execute(args)
        old, new = original / "plan.json", directory / "plan.json"
        original_plan, replayed_plan = read(old), read(new)
        estimates = []
        for x, y in zip(original_plan["batches"], replayed_plan["batches"], strict=True):
            estimates.append([x.pop("estimate_mib"), y.pop("estimate_mib")])
        if original_plan != replayed_plan:
            raise ValueError(f"{library} plan changed beyond K memory estimates")
        records["plan_replay"].append({
            "publication": library, "argv": args, "old_plan_sha256": digest(old),
            "plan_sha256": digest(new), "old_and_reproduced_estimate_mib_by_batch": estimates,
            "other_plan_fields_equal": True,
        })
        for job in pub["jobs"]:
            src = Path(job["artifact"])
            dst = directory / src.relative_to(original)
            dst.parent.mkdir(exist_ok=True)
            os.link(src, dst)
            cmd = SCOPE + [str(PLANNER), "worker", report["export"], str(directory),
                           job["stage"], str(job["index"])]
            result = execute(cmd)
            if result["created"] or digest(src) != digest(dst):
                raise ValueError(f"worker did not authenticate {src}")
            records["worker_replay"].append({"publication": library, "argv": cmd, "result": result,
                                             "artifact_sha256": digest(dst)})
        print(library, flush=True)
    records["planner_sha256_after"] = digest(PLANNER)
    if records["planner_sha256_before"] != records["planner_sha256_after"]:
        raise ValueError("planner executable changed")
    (dest / "record.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: b4-replay-workers.py FRESH-OUTPUT-DIRECTORY")
    replay(Path(sys.argv[1]))
