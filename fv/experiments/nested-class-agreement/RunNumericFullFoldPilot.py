"""Run NumericFullFoldPilot.lean on one inventoried root: RunNumericFullFoldPilot.py ROOT."""
import os, subprocess, sys
from pathlib import Path
project = Path(__file__).resolve().parents[2]
mathlib = Path("/root/vlean-ext/mathlib4")
def lp(p): return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=p, text=True, timeout=60).strip().split(":")
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(dict.fromkeys(lp(project) + lp(mathlib)))
env["VLEAN_NESTED_DIAGNOSTIC_TARGET"] = sys.argv[1]
lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
native = project / ".lake/packages/con-leche/.lake/build/lib/libcon_x2dleche_ConLecheNative.so"
script = Path(__file__).with_name("NumericFullFoldPilot.lean").resolve()
try:
    r = subprocess.run([lean, f"--load-dynlib={native}", str(script)], cwd=project, env=env,
                       stdout=sys.stdout, stderr=sys.stderr, text=True, timeout=840)
except subprocess.TimeoutExpired:
    print("BLOCK TIMEOUT (840 seconds)", file=sys.stderr, flush=True)
    raise SystemExit(124)
raise SystemExit(r.returncode)
