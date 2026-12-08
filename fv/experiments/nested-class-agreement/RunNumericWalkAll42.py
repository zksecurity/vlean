"""Run NumericWalkPilot.lean on every inventoried root, serially and resumably.

python3 RunNumericWalkAll42.py [OUT]   (default NumericWalkAll42.txt; roots already recorded are skipped)
"""
import subprocess, sys, time
from pathlib import Path
here = Path(__file__).resolve().parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "NumericWalkAll42.txt"
roots = [l[4:].strip() for l in (here / "NumericRowAll42.txt").read_text().splitlines() if l.startswith("=== ")]
done = {l[4:].strip() for l in out.read_text().splitlines() if l.startswith("=== ")} if out.exists() else set()
for root in roots:
    if root in done:
        continue
    t = time.time()
    try:
        r = subprocess.run([sys.executable, str(here / "RunNumericWalkPilot.py"), root], capture_output=True,
                           text=True, timeout=900)
        body = [l for l in r.stdout.splitlines() if l.startswith("##") or l.startswith("   ")]
        err = [l for l in r.stderr.splitlines() if "error" in l][:3]
        status = "" if r.returncode == 0 else f"   EXIT {r.returncode}: " + " | ".join(err)
    except subprocess.TimeoutExpired:
        body, status = [], "   TIMEOUT (900 s)"
    with out.open("a") as f:
        f.write(f"=== {root}\n" + "\n".join(body) + ("\n" if body else "") + (status + "\n" if status else "")
                + f"   (wall {round(time.time() - t)} s)\n")
