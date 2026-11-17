#!/usr/bin/env python3
"""Compare the importer's axiom sets with Lean on a random sample of theorems.

Usage: check_axioms.py AXIOMS.tsv PROJECT_DIR IMPORT_MODULE [N] [SEED]

AXIOMS.tsv is written by `vlean-import --axioms`. PROJECT_DIR is a Lake project in which
`lake env lean` can `import IMPORT_MODULE` (e.g. a Mathlib checkout and `Mathlib`). Samples N
theorems (default 200) whose names can be written in source (no `_private` prefix, no numeric
components) and asks Lean for each one's axioms in two ways:

* `reach`: the axioms reachable from the theorem, following exactly the edges of Lean's
  `CollectAxioms` (type and value of definitions, theorems, opaques; type of axioms, constructors,
  recursors; type and constructors of inductives), computed by plain graph search per theorem.
  This is the semantics `#print axioms` intends and `DESIGN.md` section 6.4 specifies.
* `print`: `#print axioms`. Its cache (`CollectAxioms.collect`, Lean v4.36.0) records an
  inductive's result while one of its constructors is still being processed, so it can
  under-approximate; such differences are reported but do not fail the check.

Exit status 1 if any sampled theorem disagrees with `reach` or gets no answer.
"""
import os
import random
import re
import subprocess
import sys
import tempfile

PRELUDE = r"""
open Lean Elab Command in
elab "#vlean_axioms " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let mut seen : NameSet := {}
    let mut stack : Array Name := #[id.getId]
    let mut axs : Array Name := #[]
    while stack.size > 0 do
      let c := stack.back!
      stack := stack.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let deps : Array Name := match ci with
        | .axiomInfo v => v.type.getUsedConstants
        | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
        | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
        | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
        | .quotInfo _ => #[]
        | .ctorInfo v => v.type.getUsedConstants
        | .recInfo v => v.type.getUsedConstants
        | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
      if ci matches .axiomInfo _ then axs := axs.push c
      stack := stack ++ deps
    IO.println s!"VLEAN_REACH {id.getId} := {axs.toList}"
"""


def lean_ident(name: str) -> str:
    return ".".join("«" + c + "»" for c in name.split("."))


def clean(name: str) -> str:
    return name.replace("«", "").replace("»", "")


def parse_list(s: str) -> set:
    return set(clean(a.strip()) for a in s.strip().strip("[]").split(",") if a.strip())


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
    src = f"import {module}\n{PRELUDE}\n"
    src += "".join(f"#print axioms {lean_ident(s)}\n#vlean_axioms {lean_ident(s)}\n" for s in sample)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(src)
        path = f.name
    out = subprocess.run(["lake", "env", "lean", path], cwd=project, capture_output=True, text=True)
    os.unlink(path)
    text = out.stdout + out.stderr
    printed = {}
    # `#print axioms` messages may be wrapped; undo the wrapping before matching.
    unwrapped = re.sub(r"\n\s+", " ", text)
    for m in re.finditer(r"'([^']*(?:'[^' ][^']*)*)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", unwrapped):
        printed[clean(m.group(1))] = parse_list(m.group(2) or "")
    reach = {}
    for m in re.finditer(r"VLEAN_REACH (.*) := \[(.*)\]", text):
        reach[clean(m.group(1))] = parse_list(m.group(2))
    bad = 0
    print_diff = 0
    missing = [s for s in sample if s not in reach]
    for s in sample:
        if s in reach and reach[s] != ours[s]:
            bad += 1
            print(f"MISMATCH {s}: ours {sorted(ours[s])} reach {sorted(reach[s])}")
        if s in printed and printed[s] != ours[s]:
            print_diff += 1
            print(f"print-axioms differs {s}: ours {sorted(ours[s])} #print axioms {sorted(printed[s])}")
    print(f"sampled {len(sample)}; answered {len(sample) - len(missing)}; "
          f"mismatches with reachability {bad}; differences from #print axioms {print_diff}")
    if missing:
        print("no answer for:", missing[:10])
        print(text[:3000])
    sys.exit(1 if bad or missing else 0)


if __name__ == "__main__":
    main()
