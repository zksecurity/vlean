#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shopt -s nullglob
configs=(challenges/*.json)
if (( ${#configs[@]} == 0 )); then
  echo "No comparator challenges found" >&2
  exit 1
fi

# Lake supplies the source search path for the exact packages in the manifest.
lake env python3 - "${configs[@]}" <<'PYTHON'
import json
from pathlib import Path
import subprocess
import sys
import tomllib

root = Path.cwd()
libraries = tomllib.loads(Path("lakefile.toml").read_text()).get("lean_lib", [])
if sorted(lib["name"] for lib in libraries) != ["Proof", "Spec"]:
    sys.exit("Expected exactly the Spec and Proof libraries")

pending = list(Path("Spec").rglob("*.lean"))
for config in sys.argv[1:]:
    module = json.loads(Path(config).read_text())["challenge_module"]
    if not module.startswith("Spec."):
        sys.exit(f"{config}: challenge_module must start with Spec.")
    pending.append(Path(*module.split(".")).with_suffix(".lean"))

seen = set()
while pending:
    source = pending.pop().resolve()
    if source in seen:
        continue
    seen.add(source)
    imports = subprocess.check_output(["lean", "--src-deps", source], text=True)
    for line in imports.splitlines():
        dep = Path(line).resolve()
        if dep == root / "Proof.lean" or dep.is_relative_to(root / "Proof"):
            sys.exit(f"{source} imports {dep}")
        if dep.is_relative_to(root) and not dep.is_relative_to(root / ".lake/packages"):
            pending.append(dep)
PYTHON

for config in "${configs[@]}"; do
  lake comparator --config "$config"
done
