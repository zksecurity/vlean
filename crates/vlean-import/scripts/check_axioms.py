#!/usr/bin/env python3
"""Compare the importer's axiom sets with Lean's `#print axioms` on a random sample of theorems.

Usage: check_axioms.py AXIOMS.tsv PROJECT_DIR IMPORT_MODULE [N] [SEED]

AXIOMS.tsv is written by `vlean-import --axioms`. PROJECT_DIR is a Lake project in which
`lake env lean` can `import IMPORT_MODULE` (e.g. a Mathlib checkout and `Mathlib`). Samples N
theorems (default 200) whose names can be written in source (no `_private` prefix, no numeric
components), runs `#print axioms` on each, and compares the sets. Exit status 1 on any mismatch.
"""
import os
import random
import re
import subprocess
import sys
import tempfile


def lean_ident(name: str) -> str:
    # Escape every component with guillemets; component boundaries are dots outside guillemets.
    return ".".join("«" + c + "»" for c in name.split("."))


def main():
    tsv, project, module = sys.argv[1], sys.argv[2], sys.argv[3]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    ours = {}
    for line in open(tsv, encoding="utf-8"):
        name, kind, _addr, axioms = line.rstrip("\n").split("\t")
        if kind != "Theorem":
            continue
        parts = name.split(".")
        if name.startswith("_") or any(p.isdigit() or p == "" or "«" in p or "»" in p for p in parts):
            continue
        ours[name] = set(a for a in axioms.split(",") if a)
    rng = random.Random(seed)
    sample = rng.sample(sorted(ours), min(n, len(ours)))
    src = f"import {module}\n" + "".join(f"#print axioms {lean_ident(s)}\n" for s in sample)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(src)
        path = f.name
    out = subprocess.run(["lake", "env", "lean", path], cwd=project, capture_output=True, text=True)
    os.unlink(path)
    text = out.stdout + out.stderr
    # Messages: 'N' depends on axioms: [a, b]  |  'N' does not depend on any axioms
    pat = re.compile(r"^'(.*)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", re.M)
    lean = {}
    for m in pat.finditer(text):
        lean[m.group(1)] = set(a.strip() for a in (m.group(2) or "").split(",") if a.strip())
    mismatches = 0
    missing = [s for s in sample if s not in lean]
    for s in sample:
        if s in lean and lean[s] != ours[s]:
            mismatches += 1
            print(f"MISMATCH {s}: ours {sorted(ours[s])} lean {sorted(lean[s])}")
    print(f"sampled {len(sample)}, answered by Lean {len(sample) - len(missing)}, mismatches {mismatches}")
    if missing:
        print("no answer for:", missing[:10], "..." if len(missing) > 10 else "")
        print(text[:2000])
    sys.exit(1 if mismatches or missing else 0)


if __name__ == "__main__":
    main()
