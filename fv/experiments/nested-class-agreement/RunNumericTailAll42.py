"""Run exact raw tail components serially, with a 14-minute resumable budget.

python3 RunNumericTailAll42.py [OUT]
Only blocks with RESULT PASS are skipped on resumption. This does not run
or claim complete-certificate validation.
"""
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "NumericTailAll42.txt"
roots = [b["names"][0] for b in json.loads((here / "MathlibNestedInventory.json").read_text())["blocks"]]
done = set()
if out.exists():
    for block in out.read_text().split("=== ")[1:]:
        if "RESULT PASS" in block:
            done.add(block.splitlines()[0].strip())
deadline = time.monotonic() + 14 * 60 - 15
failed = False
for root in roots:
    if root in done:
        continue
    remaining = deadline - time.monotonic()
    if remaining < 15:
        print("BUDGET: resume to run the remaining blocks", flush=True)
        raise SystemExit(2)
    start = time.monotonic()
    proc = subprocess.Popen([sys.executable, str(here / "RunNumericTailPilot.py"), root],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        stdout, stderr = proc.communicate(timeout=min(840, remaining))
        ok = proc.returncode == 0
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGTERM)
        try:
            stdout, stderr = proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            stdout, stderr = proc.communicate()
        ok = False
        stderr += "\nTIMEOUT\n"
    elapsed = round(time.monotonic() - start, 2)
    with out.open("a") as f:
        f.write(f"=== {root}\n{stdout}")
        if stderr:
            f.write(stderr[-5000:] + "\n")
        f.write(f"RESULT {'PASS' if ok else 'FAIL'} ({elapsed} s)\n")
    print(f"{root}: {'PASS' if ok else 'FAIL'} ({elapsed} s)", flush=True)
    failed = failed or not ok
raise SystemExit(1 if failed else 0)
