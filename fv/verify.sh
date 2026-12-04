#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shopt -s nullglob
configs=(challenges/*.json)
if (( ${#configs[@]} == 0 )); then
  echo "No comparator challenges found" >&2
  exit 1
fi

python3 - "${configs[@]}" <<'PYTHON'
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

root = Path.cwd()
package = tomllib.loads(Path("lakefile.toml").read_text())
libraries = [{"name": n, "globs": [n + ".+"]} for n in ("Proof", "Spec")]
if package.get("srcDir", ".") != ".":
    sys.exit("Expected the package source directory to be the project root")
if sorted(package.get("lean_lib", []), key=lambda lib: lib["name"]) != libraries:
    sys.exit("Unexpected Lean library configuration")
dependency = {"name": "con-leche", "git": "https://github.com/leanprover/con-leche",
              "rev": "f619b39396be03e2a51ee96aa9ff20f9df6f3b78"}
if package.get("require") != [dependency]:
    sys.exit("Expected the pinned con-leche dependency")

# Use Lake’s source search path after validating the package configuration.
os.environ["LEAN_SRC_PATH"] = subprocess.check_output(
    ["lake", "env", "printenv", "LEAN_SRC_PATH"], text=True).strip()
toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()).resolve()
pending = list(Path("Spec").rglob("*.lean"))
for config in sys.argv[1:]:
    module = json.loads(Path(config).read_text())["challenge_module"]
    if not module.startswith("Spec."):
        sys.exit(f"{config}: challenge_module must start with Spec.")
    pending.append(Path(*module.split(".")).with_suffix(".lean"))

if any(not p.resolve().is_relative_to(root / "Spec") for p in pending):
    sys.exit("Expected trusted sources under Spec/")

seen = set()
while pending:
    source = pending.pop().resolve()
    if source in seen:
        continue
    seen.add(source)
    if not (source.is_relative_to(toolchain / "src/lean") or source.is_relative_to(root / "Spec") or
            source.is_relative_to(root / ".lake/packages/con-leche")):
        sys.exit(f"Untrusted source in import closure: {source}")
    imports = subprocess.check_output(["lean", "--src-deps", source], text=True)
    pending.extend(Path(line) for line in imports.splitlines())
PYTHON

for config in "${configs[@]}"; do
  lake comparator --config "$config"
done
