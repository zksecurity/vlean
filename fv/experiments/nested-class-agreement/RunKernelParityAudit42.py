"""Serial, resumable audit of the inventoried nested blocks (phase `audit42` of KernelParityPilot).

Writes one JSON line per block to the output file; a block already recorded is skipped on resume.
Per block 840 seconds; the whole batch stops after `--budget` seconds (default 900) and reports progress.
Usage: RunKernelParityAudit42.py OUTPUT.ndjson [--budget SECONDS]
"""
import argparse, json, os, subprocess, sys, time
from pathlib import Path

here = Path(__file__).resolve().parent
project = here.parents[1]
mathlib = Path("/root/vlean-ext/mathlib4")

def lp(p):
    return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=p, text=True, timeout=60).strip().split(":")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("--budget", type=int, default=900)
    args = ap.parse_args()
    inventory = json.loads((here / "MathlibNestedInventory.json").read_text())["blocks"]
    done = set()
    if args.output.exists():
        for line in args.output.read_text().splitlines():
            if line.strip():
                done.add(json.loads(line)["root"])
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(dict.fromkeys(lp(project) + lp(mathlib)))
    env["VLEAN_PILOT_PHASE"] = "audit42"
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
    native = project / ".lake/packages/con-leche/.lake/build/lib/libcon_x2dleche_ConLecheNative.so"
    script = here / "KernelParityPilot.lean"
    started = time.monotonic()
    ran = 0
    for block in inventory:
        root = block["names"][0]
        if root in done:
            continue
        if time.monotonic() - started > args.budget:
            print(f"budget reached after {ran} new blocks; {len(inventory) - len(done) - ran} remain", flush=True)
            return
        env["VLEAN_NESTED_DIAGNOSTIC_TARGET"] = root
        t = time.monotonic()
        try:
            r = subprocess.run([str(lean), f"--load-dynlib={native}", str(script)], cwd=project, env=env,
                               capture_output=True, text=True, timeout=840)
            out, code = r.stdout, r.returncode
        except subprocess.TimeoutExpired:
            out, code = "", -9
        entry = {"root": root, "exit": code, "seconds": round(time.monotonic() - t, 1),
                 "verdict": None, "calls": None, "changed": None, "keys": []}
        for line in out.splitlines():
            parts = line.split("\t")
            if parts[0] == "SUMMARY":
                entry["verdict"], entry["calls"], entry["changed"] = parts[2], int(parts[3]), int(parts[4])
            elif parts[0] == "KEY":
                entry["keys"].append({"input": parts[2], "nf": parts[3], "count": int(parts[4]), "example": parts[5]})
            elif parts[0] == "FAILED":
                entry["failed"] = parts[2]
        with args.output.open("a") as f:
            f.write(json.dumps(entry) + "\n")
        ran += 1
        print(f"{root}: exit={code} calls={entry['calls']} changed={entry['changed']} {entry['seconds']}s", flush=True)
    print(f"done: {ran} new blocks", flush=True)

main()
