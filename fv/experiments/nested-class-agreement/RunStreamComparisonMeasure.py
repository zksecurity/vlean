"""Run StreamComparisonMeasure.lean on one inventoried root: python3 RunStreamComparisonMeasure.py ROOT [lambda|stream]."""
import os, subprocess, sys, time
from pathlib import Path
project = Path(__file__).resolve().parents[2]
mathlib = Path("/root/vlean-ext/mathlib4")
def lp(p): return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=p, text=True, timeout=60).strip().split(":")
paths = list(dict.fromkeys(lp(project) + lp(mathlib)))
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(paths)
env["VLEAN_NESTED_DIAGNOSTIC_TARGET"] = sys.argv[1]
env["VLEAN_NESTED_DIAGNOSTIC_PHASE"] = sys.argv[2] if len(sys.argv) > 2 else "stream"
lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
native = project / ".lake/packages/con-leche/.lake/build/lib/libcon_x2dleche_ConLecheNative.so"
script = Path(__file__).with_name("StreamComparisonMeasure.lean").resolve()
result = subprocess.run([lean, f"--load-dynlib={native}", str(script)], cwd=project, env=env,
                        capture_output=True, text=True, timeout=840)
print(result.stdout, end=""); print(result.stderr, end="", file=sys.stderr)
raise SystemExit(result.returncode)
