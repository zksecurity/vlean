"""Run NumericProducerPilot.lean on one inventoried root: RunNumericProducerPilot.py ROOT."""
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
script = Path(__file__).with_name("NumericProducerPilot.lean").resolve()
r = subprocess.run([lean, f"--load-dynlib={native}", str(script)], cwd=project, env=env,
                   capture_output=True, text=True, timeout=840)
print(r.stdout, end=""); print(r.stderr[-3000:], end="", file=sys.stderr)
raise SystemExit(r.returncode)
