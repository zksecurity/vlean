"""Run ExportFullFoldPilot.lean on one lean4export file: RunExportFullFoldPilot.py EXPORT [FROM [COUNT [CONTROL]]]. CONTROL (natSurplus, direct, beta, zeta, delta)
builds that control on the export's List and Nat prefix instead of running the export's targets.

Every nested inductive declaration of the export (one with auxiliary recursors) is a target; its prefix is
the declarations before it. FROM and COUNT select a bounded window of targets."""
import os, subprocess, sys
from pathlib import Path
project = Path(__file__).resolve().parents[2]
mathlib = Path("/root/vlean-ext/mathlib4")
def lp(p): return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=p, text=True, timeout=60).strip().split(":")
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(dict.fromkeys(lp(project) + lp(mathlib)))
env["VLEAN_EXPORT_PATH"] = str(Path(sys.argv[1]).resolve())
if len(sys.argv) > 2: env["VLEAN_EXPORT_FROM"] = sys.argv[2]
if len(sys.argv) > 3: env["VLEAN_EXPORT_COUNT"] = sys.argv[3]
if len(sys.argv) > 4: env["VLEAN_CONTROL"] = sys.argv[4]
lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
native = project / ".lake/packages/con-leche/.lake/build/lib/libcon_x2dleche_ConLecheNative.so"
script = Path(__file__).with_name("ExportFullFoldPilot.lean").resolve()
try:
    r = subprocess.run([lean, f"--load-dynlib={native}", str(script)], cwd=project, env=env,
                       stdout=sys.stdout, stderr=sys.stderr, text=True, timeout=840)
except subprocess.TimeoutExpired:
    print("BLOCK TIMEOUT (840 seconds)", file=sys.stderr, flush=True)
    raise SystemExit(124)
raise SystemExit(r.returncode)
