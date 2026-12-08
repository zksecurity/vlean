"""Run the full constructed-context certificate producer, serially and resumably.

python3 RunNumericFullFoldAll42.py [OUT]

This checks the entire RelaxedCertificate, including source, literal, freshness
and stage support at Fact.context (foldFacts hist), the facts the Spec publications give the
decoded prerequisite history. Prefix term typing remains unvalidated; protected
identities must authenticate. Each invocation has a 14-minute budget. Resuming
skips successful blocks only when the harness and its local Lean imports match.
"""
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time
from pathlib import Path

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "NumericFullFoldAll42.txt"
roots = [b["names"][0] for b in json.loads((here / "MathlibNestedInventory.json").read_text())["blocks"]]
digest = hashlib.sha256()
project = here.parents[1]
sources = {here / "RunNumericFullFoldPilot.py", Path(__file__).resolve(),
           here / "MathlibNestedInventory.json", project / "lake-manifest.json",
           project / "lean-toolchain"}
pending = [here / "NumericFullFoldPilot.lean"]
while pending:
    source = pending.pop()
    if source in sources:
        continue
    sources.add(source)
    for imports in re.findall(r"^import\s+([^\n]+)", source.read_text(), re.MULTILINE):
        for module in imports.split():
            dependency = project / (module.replace(".", "/") + ".lean")
            if dependency.is_file():
                pending.append(dependency)
for source in sorted(sources):
    digest.update(str(source.relative_to(project)).encode())
    digest.update(b"\0")
    digest.update(source.read_bytes())
    digest.update(b"\0")
mathlib = Path("/root/vlean-ext/mathlib4")
digest.update(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib))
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
