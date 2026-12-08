"""Run one diagnostic block with existing Mathlib oleans, under a time limit.

No export or dependency is generated. The caller supplies an inventoried root;
the output is a checker/typing diagnostic, not final certificate acceptance.
"""

import argparse
import os
import subprocess
import time
from pathlib import Path


def lake_paths(project):
    return subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True, timeout=60
    ).strip().split(":")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("output", type=Path)
    parser.add_argument("--mathlib", type=Path, default=Path("/root/vlean-ext/mathlib4"))
    parser.add_argument("--phase", choices=("baseline", "selection", "terms", "extended", "sites", "leaves", "rows"), default="baseline")
    args = parser.parse_args()
    project = Path(__file__).resolve().parents[2]
    paths = list(dict.fromkeys(lake_paths(project) + lake_paths(args.mathlib)))
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(paths)
    env["VLEAN_NESTED_DIAGNOSTIC_TARGET"] = args.target
    env["VLEAN_NESTED_DIAGNOSTIC_PHASE"] = args.phase
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
    native = project / ".lake/packages/con-leche/.lake/build/lib/libcon_x2dleche_ConLecheNative.so"
    if not native.is_file():
        raise FileNotFoundError(native)
    script = Path(__file__).with_name("MathlibPublicDiagnostic.lean").resolve()
    started = time.monotonic()
    with args.output.open("w") as output:
        result = subprocess.run(
            [lean, f"--load-dynlib={native}", str(script)], cwd=project, env=env,
            stdout=output, stderr=subprocess.STDOUT, timeout=840,
        )
    print(f"{args.target}: exit={result.returncode} seconds={time.monotonic()-started:.2f}")
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
