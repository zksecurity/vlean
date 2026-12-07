#!/usr/bin/env python3
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

def require(condition, message):
    if not condition:
        sys.exit(message)

def unique_keys(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "Duplicate JSON key")
    return result

def read_json(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_keys)

os.chdir(Path(__file__).resolve().parent)
root = Path.cwd()
require(list(root.glob("lakefile.*")) == [root / "lakefile.toml"], "Expected only lakefile.toml")
require(Path("lean-toolchain").read_bytes() == b"leanprover/lean4:v4.36.0\n", "Unexpected lean-toolchain")
url = "https://github.com/leanprover/con-leche"
rev = "f619b39396be03e2a51ee96aa9ff20f9df6f3b78"
package = tomllib.loads(Path("lakefile.toml").read_text())
require(package == {
    "name": "vlean-fv", "defaultTargets": ["Spec", "Proof"],
    "lean_lib": [{"name": n, "globs": [n + ".+"]} for n in ("Spec", "Proof")],
    "require": [{"name": "con-leche", "git": url, "rev": rev}],
}, "Unexpected lakefile.toml configuration")
expected_manifest = {
    "version": "1.3.0", "name": "«vlean-fv»", "lakeDir": ".lake",
    "packagesDir": ".lake/packages", "fixedToolchain": False,
    "packages": [{"name": "«con-leche»", "type": "git", "url": url, "rev": rev,
                  "inputRev": rev, "subDir": None, "scope": "", "inherited": False,
                  "manifestFile": "lake-manifest.json", "configFile": "lakefile.lean"}],
}
manifest = read_json(Path("lake-manifest.json"))
# JSON distinguishes false from 0, which Python dictionary equality treats as equal.
require(json.dumps(manifest, sort_keys=True) == json.dumps(expected_manifest, sort_keys=True),
        "Unexpected lake-manifest.json configuration")

dep = root / ".lake/packages/con-leche"

def check_checkout():
    git = ["git", "-C", dep]
    require(subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() == rev,
            "Expected con-leche at the pinned revision")
    require(not subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=all"]),
            "Expected a clean con-leche checkout")

if dep.exists():
    check_checkout()
src_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_SRC_PATH"], text=True).rstrip("\n")
check_checkout()  # Lake can fetch the pin on the first run.
toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()).resolve()
# Lake advertises auxiliary search roots, but only library sources may enter the closure below.
allowed = {root, dep, dep / "tests", dep / "whitepaper", toolchain / "src/lean/lake"}
require(all(p and Path(p).resolve() in allowed for p in src_path.split(os.pathsep)),
        "Unexpected directory in LEAN_SRC_PATH")

configs = {p: read_json(p) for p in sorted(Path("challenges").glob("*.json"))}
require(configs, "No comparator challenges found")
require(not any(p.is_symlink() and p.is_dir() for p in Path("Spec").rglob("*")),
        "Symlinked directory under Spec/")
pending = list(Path("Spec").rglob("*.lean"))
modules = {".".join(p.with_suffix("").parts): p for p in pending}
for path, cfg in configs.items():
    require(set(cfg) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"},
            f"{path}: unexpected challenge configuration keys")
    module = cfg["challenge_module"]
    require(module.startswith("Spec.") and module in modules, f"{path}: expected a module under Spec.")
    require(cfg["solution_module"].startswith("Proof."), f"{path}: solution_module must start with Proof.")
    require(isinstance(cfg["permitted_axioms"], list) and
            set(cfg["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"},
            f"{path}: unexpected permitted_axioms")
covered = {cfg["challenge_module"] for cfg in configs.values()}
for module, source in modules.items():
    if source.name == "Challenge.lean":
        require(module in covered, f"Missing comparator configuration for {module}")

require(all(p.resolve().is_relative_to(root / "Spec") for p in pending), "Expected trusted sources under Spec/")
seen = set()
while pending:
    source = pending.pop().resolve()
    if source in seen:
        continue
    seen.add(source)
    require(source != dep / "ConLeche/Frontend/ExportC.lean",
            "Export parsing belongs in the link check outside the trusted specification")
    require(any(source.is_relative_to(base) for base in (toolchain / "src/lean", root / "Spec", dep / "ConLeche")),
            f"Untrusted source in import closure: {source}")
    imports = subprocess.check_output(["lean", "--src-deps", source], text=True,
                                      env={**os.environ, "LEAN_SRC_PATH": src_path})
    pending.extend(Path(line) for line in imports.splitlines())

subprocess.run(["lake", "build", "Spec"], check=True)
# autoParam is absent from the records: it depends on the unsupported Lean.Syntax family.
# Only this external comparison reads the export format. Large literals use
# con-leche's native parser dependency, which Lake resolves for the platform.
subprocess.run(["lake", "build", "+ConLeche.Frontend.ExportC:olean"], check=True)
native = subprocess.check_output(["lake", "query", "con-leche/ConLecheNative:shared"], text=True).strip()
exports = sorted((root.parent / "tests/lean").glob("*.ndjson"))
subprocess.run(["lake", "env", "lean", "--load-dynlib=" + native, "--run", "/dev/stdin", *exports], text=True, check=True, input="""
import Spec.TermAdmission.Reserved
import ConLeche.Frontend.ExportC
open VLean.Core.Admission.Reserved
def main (paths : List String) : IO Unit := do
  let names := ["optParam", "outParam", "semiOutParam", "eagerReduce"]
  let mut seen := #[]
  for path in paths do
    let text ← IO.FS.readFile path
    let .ok parsed := ConLeche.Frontend.parseExportD text
      | throw <| IO.userError s!"could not parse {path}"
    for d in parsed.decls do
      for key in names do
        let n := ConLeche.Name.str .anonymous key
        if d.names.contains n then
          unless record n == some d do
            throw <| IO.userError s!"{path}: {key} differs from its reserved record"
          seen := seen.push key
  for key in names do
    unless seen.contains key do throw <| IO.userError s!"no export contains {key}"
""")

# Read theorem constants owned by the compiled challenge module, including private
# declarations. Lean supplies their fully qualified names regardless of source layout.
for path, cfg in configs.items():
    module = cfg["challenge_module"]
    subprocess.run(["lake", "build", "+" + module + ":olean"], check=True)
    names = subprocess.check_output(["lake", "env", "lean", "--run", "/dev/stdin", module], text=True, input="""
import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := args.head!.toName
  let env ← importModules #[{module := mod}] {} (level := .private)
  let some idx := env.getModuleIdx? mod | throw <| IO.userError "missing challenge module"
  let names := env.constants.fold (init := #[]) fun acc name info =>
    if info.isTheorem && env.getModuleIdxFor? name == some idx then acc.push name.toString else acc
  IO.println (toJson names).compress
""")
    require(isinstance(cfg["theorem_names"], list) and set(cfg["theorem_names"]) == set(json.loads(names)),
            f"{path}: theorem_names differ from the theorems in {module}")

for path in configs:
    subprocess.run(["lake", "comparator", "--config", path], check=True)
    check_checkout()
