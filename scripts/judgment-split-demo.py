#!/usr/bin/env python3
"""Bounded G4 measurements. Run from the checkout containing the Init export."""
import argparse
import datetime
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "target/g-run/g4"
REPORT = ROOT / "docs/reports/judgment-split"
BIN = ROOT / "target/release"
INIT = ROOT / "target/c3-native-init.ndjson"
UNITS = ROOT / "docs/reports/certificate-reuse/init-units.ndjson.gz"
GRAPH = ROOT / "target/s3/depgraph.json"
MEMORY = 10240
RECORD_ROWS = 2097152


def read(path):
    return json.loads(path.read_bytes())


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=2) + "\n")
    tmp.replace(path)


def scope(folder, label, command, seconds, mib, extra=()):
    folder.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    log = folder / (label + ".log")
    stats = folder / (label + ".time")
    args = ["/usr/bin/time", "-o", stats, "-f", "%M", "/usr/bin/systemd-run",
            "--scope", "-q", "-p", f"RuntimeMaxSec={seconds}", "-p", f"MemoryMax={mib}M",
            "-p", "MemorySwapMax=0", *extra, *command]
    with log.open("w") as output:
        p = subprocess.run(args, stdout=output, stderr=subprocess.STDOUT, cwd=ROOT)
    lines = log.read_text(errors="replace").splitlines()
    return dict(exit=p.returncode, seconds=time.monotonic()-start,
                peak_rss_kib=int(stats.read_text().splitlines()[-1]), log=str(log.relative_to(ROOT)),
                tail=[line[-1500:] for line in lines[-3:]])


def publication(folder, export, coverage, names, target, rows, plan_seconds):
    plan = BIN / "vlean-plan"
    run = folder / "proof"
    rec = dict(name=target, record_rows=RECORD_ROWS, proof_rows=rows, memory_mib=MEMORY)
    args = [plan, "plan", export, run, "--coverage", coverage, "--strict",
            "--rows", str(rows), "--record-rows", str(RECORD_ROWS), "--memory-mib", str(MEMORY)]
    for name in names:
        args.extend(["--name", name])
    rec["plan"] = scope(folder, "plan", args, plan_seconds, 14336)
    if rec["plan"]["exit"]:
        rec["limiting_operation"] = "strict planning"
        return rec
    p = read(run / "plan.json")
    manifest = p["manifest"]
    candidates = [(i,j,e) for i,b in enumerate(manifest["batches"])
                  for j,e in enumerate(b) if e["name"] == target]
    if len(candidates) != 1:
        rec["exclusions"] = [x for x in p["excluded"] if x["name"] in names]
        rec["limiting_operation"] = "strict dependency selection"
        return rec
    rec["pieces"] = [dict(batch=int(i), **piece["cost"]) for i,piece in p.get("pieces", {}).items()]
    rec["prunes"] = [dict(node=i, items=len(pr["items"]), path_rows=pr["path_rows"],
                          padded_cells=pr["padded_item_and_path_cells"])
                     for i,pr in p.get("prunes", {}).items()]
    # The pipeline starts a fresh systemd scope per worker. Bound its lifetime
    # independently of both the Python caller and the parent pipeline scope.
    wrapper = folder / "bin" / "systemd-run"
    wrapper.parent.mkdir(exist_ok=True)
    wrapper.write_text('#!/bin/sh\nexec /usr/bin/systemd-run -p RuntimeMaxSec=600 "$@"\n')
    wrapper.chmod(0o755)
    rec["run"] = scope(folder, "run", ["env", "PATH="+str(wrapper.parent)+":"+os.environ["PATH"],
                                      plan, "run", export, run], 3600, 14336)
    rec["jobs"] = [json.loads(line) for line in (folder/"run.log").read_text().splitlines()
                   if line.startswith('{"created"')]
    if rec["run"]["exit"]:
        rec["limiting_operation"] = "proof pipeline"
        return rec
    i,j,entry = candidates[0]
    opening = folder/"opening.json"
    with opening.open("w") as out:
        subprocess.run([plan,"opening",run/"manifest.json",str(i),str(j)],stdout=out,check=True)
    # Read component identities and allowed axiom names from the same export.
    allowed = {tuple(a) for a in entry["axioms"]}
    ax_names = {e["name"] for b in manifest["batches"] for e in b if tuple(e["address"]) in allowed}
    policy = folder/"policy.json"
    save(policy,dict(root=manifest["after_root"], theorem=components(export,target),
                     allowed_axioms=[components(export,n) for n in sorted(ax_names)], before=[]))
    rec["verify"] = scope(folder, "verify", [BIN/"vlean-verify","--strict-publication",
                         run/"manifest.json",export,policy,opening,run/"final.proof"],180,10240)
    if rec["verify"]["exit"] == 0:
        rec["verified_members"] = [e["address"] for b in manifest["batches"] for e in b]
    return rec


def components(export, target):
    names = {0: ("", [])}
    with export.open() as f:
        for line in f:
            if '"in"' not in line:
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str") or row["num"]
                prefix, path = names[part["pre"]]
                key = "str" if "str" in part else "num"
                value = part["str"] if key == "str" else part["i"]
                spelling = (prefix+"." if prefix else "")+str(value)
                names[row["in"]] = spelling, path+[{key:value}]
                if spelling == target:
                    return names[row["in"]][1]
    raise ValueError(f"missing {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--small",action="store_true")
    mode.add_argument("--indices")
    mode.add_argument("--count-strict",action="store_true")
    parser.add_argument("--strict",action="store_true")
    args = parser.parse_args()
    os.environ["RAYON_NUM_THREADS"] = "8"
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    folder = WORK / stamp
    if args.small:
        if not args.strict:
            parser.error("--small requires --strict")
        result = publication(folder,ROOT/"tests/lean/PhaseA.ndjson",
                             ROOT/"target/coverage-fixture-PhaseA/units.ndjson",
                             ["idProof"],"idProof",12,180)
        save(REPORT/"small.json",result)
        print(json.dumps({k:v for k,v in result.items() if k != "jobs"}))
        return int(not result.get("verified_members") or len(result["pieces"]) < 2)
    raise SystemExit("unknown mode")


if __name__ == "__main__":
    raise SystemExit(main())
