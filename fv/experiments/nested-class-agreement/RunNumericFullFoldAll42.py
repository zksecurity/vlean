"""Run the full constructed-context certificate producer, serially and resumably.

python3 RunNumericFullFoldAll42.py [OUT]

This checks the entire RelaxedCertificate, including source, literal, freshness
and stage support at Fact.context (foldFacts hist), the facts the Spec publications give the
decoded prerequisite history. That the prefix itself is admitted (its term-typing
steps and the authenticity of protected names) is a separate, unvalidated premise. Each invocation has a 14-minute budget.
Only successful blocks from the same harness are skipped when resuming.
"""
import hashlib
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "NumericFullFoldAll42.txt"
roots = [b["names"][0] for b in json.loads((here / "MathlibNestedInventory.json").read_text())["blocks"]]
digest = hashlib.sha256()
for source in ("NumericFullFoldPilot.lean", "RunNumericFullFoldPilot.py", Path(__file__).name):
    digest.update((here / source).read_bytes())
signature = f"HARNESS SHA256 {digest.hexdigest()}"
done = set()
if out.exists():
    prior = out.read_text()
    if prior.splitlines()[0] != signature:
        raise SystemExit("The output belongs to a different harness; choose a new output file.")
    for block in prior.split("=== ")[1:]:
        if "RESULT PASS" in block:
            done.add(block.splitlines()[0].strip())
else:
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=here, text=True).strip()
    out.write_text(f"{signature}\nPROOF REVISION {revision}\n"
                   "CONTEXT Fact.context (foldFacts decoded prerequisite history); prefix Admits and term typing PENDING\n")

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
    proc = subprocess.Popen([sys.executable, str(here / "RunNumericFullFoldPilot.py"), root],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            start_new_session=True)
    try:
        stdout, stderr = proc.communicate(timeout=min(840, remaining))
        ok = proc.returncode == 0 and "full certificate produced true" in stdout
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
