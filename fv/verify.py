#!/usr/bin/env python3
import hashlib
from concurrent.futures import ThreadPoolExecutor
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

# Pin the Rust bodies inspected for the nested publication and slot interfaces,
# including shared typing and reduction rules. The live Lean arm checks a public
# certificate; the private compile/check/restore transcription is proof-side
# audit material, outside the trusted admission model.
nested_sources = {
    *(f"crates/vlean-circuit/src/rule/nested/{name}.rs" for name in
      ("scan", "expand", "group", "map", "restore", "recursor", "publish")),
    *(f"crates/vlean-circuit/src/rule/{name}.rs" for name in
      ("constructor", "family", "guard", "inductive", "natural", "nested", "order", "power",
       "product", "projection", "quotient", "shift", "simplify", "string", "structure")),
    *(f"crates/vlean-circuit/src/{name}.rs" for name in ("interface", "names", "rule", "store")),
}
pins = read_json(root / "nested-rule-sources.json")
require(set(pins) == nested_sources, "Unexpected nested rule source pin members")
for source, digest in pins.items():
    actual = hashlib.sha256((root.parent / source).read_bytes()).hexdigest()
    require(actual == digest, f"Nested rule source changed and needs review: {source}")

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
modules = {".".join(p.with_suffix("").parts): p for p in Path("Spec").rglob("*.lean")}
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

require(all(p.resolve().is_relative_to(root / "Spec") for p in modules.values()),
        "Expected trusted sources under Spec/")
pending = [modules[module] for module in sorted(covered)]
seen = set()

def source_imports(source):
    imports = subprocess.check_output(["lean", "--src-deps", source], text=True,
                                      env={**os.environ, "LEAN_SRC_PATH": src_path})
    return imports.splitlines()

# Source inspection is read-only. Validate each frontier before launching Lean,
# and keep Lake builds sequential since they write to the same build directory.
with ThreadPoolExecutor(max_workers=6) as executor:
    while pending:
        frontier = sorted({path.resolve() for path in pending} - seen)
        for source in frontier:
            require(source != dep / "ConLeche/Frontend/ExportC.lean",
                    "Export parsing belongs in the link check outside the trusted specification")
            require(any(source.is_relative_to(base) for base in
                        (toolchain / "src/lean", root / "Spec", dep / "ConLeche")),
                    f"Untrusted source in import closure: {source}")
        seen.update(frontier)
        pending = [Path(line) for imports in executor.map(source_imports, frontier)
                   for line in imports]

unreachable = sorted(str(path) for path in modules.values() if path.resolve() not in seen)
require(not unreachable, f"Trusted sources outside the challenge import closure: {', '.join(unreachable)}")
subprocess.run(["lake", "build", "Spec"], check=True)
# Only this external comparison reads the export format. Large literals use
# con-leche's native parser dependency, which Lake resolves for the platform.
subprocess.run(["lake", "build", "+ConLeche.Frontend.ExportC:olean",
                "+ConLeche.Frontend.NatOpGround:olean"], check=True)
native = subprocess.check_output(["lake", "query", "con-leche/ConLecheNative:shared"], text=True).strip()
exports = sorted((root.parent / "tests/lean").glob("*.ndjson"))
prelude = dep / "pins/leanprover-lean4-v4.36.0.prelude.ndjson"
fixtures = root.parent / "tests/lean"
generated = subprocess.check_output([
    "lake", "env", "lean", "--load-dynlib=" + native, "--run", "GenerateReserved.lean",
    fixtures / "NatArithmetic.ndjson", fixtures / "LiteralAdmission.ndjson",
])
require(generated == Path("Spec/TermAdmission/ReservedNatData.lean").read_bytes(),
        "Arithmetic identity records differ from the reference export")
string_identities = subprocess.check_output([
    "lake", "env", "lean", "--load-dynlib=" + native, "--run", "GenerateReserved.lean",
    "--strings", fixtures / "NatArithmetic.ndjson", fixtures / "LiteralAdmission.ndjson",
])
require(string_identities == Path("Spec/TermAdmission/ReservedStringData.lean").read_bytes(),
        "String identity records differ from the reference export")
certificate_data = subprocess.check_output([
    "lake", "env", "lean", "--load-dynlib=" + native, "--run", "GenerateCertificatePrelude.lean",
    fixtures / "NatArithmetic.ndjson", fixtures / "LiteralAdmission.ndjson",
])
require(certificate_data == Path("Spec/ArithmeticCertificate/Data.lean").read_bytes(),
        "Arithmetic certificate prelude differs from the reference exports")
string_data = subprocess.check_output([
    "lake", "env", "lean", "--load-dynlib=" + native, "--run", "GenerateCertificatePrelude.lean",
    "--strings", fixtures / "NatArithmetic.ndjson", fixtures / "LiteralAdmission.ndjson",
])
require(string_data == Path("Spec/StringCertificate/Data.lean").read_bytes(),
        "String certificate prelude differs from the reference exports")
for certificate, label in [("ArithmeticCertificate", "arithmetic"), ("StringCertificate", "string")]:
    marker = f"{label} certificate prelude accepted"
    certificate_check = subprocess.check_output(
        ["lake", "env", "lean", "--load-dynlib=" + native, "--run", "/dev/stdin"], text=True, input=f"""
import Spec.{certificate}.Accepted
open VLean.TermAdmission.{certificate}

def main : IO Unit := do
  unless @decide Accepted (inferInstanceAs (Decidable (run.isOk = true))) do
    throw (IO.userError "con-leche rejected the {label} certificate prelude")
  IO.println "{marker}"
""")
    require(certificate_check == marker + "\n", f"Unexpected {label} certificate check output")
subprocess.run(["lake", "env", "lean", "--load-dynlib=" + native, "--run", "/dev/stdin", prelude, *exports], text=True, check=True, input="""
import Spec.TermAdmission.Reserved
import Spec.TermAdmission.ReservedAutoParam
import ConLeche.Frontend.ExportC
import ConLeche.Kernel.Basis.Eq
import ConLeche.Kernel.Basis.Nat
open VLean.Core.Admission.Reserved
open ConLeche

def blockIdentity (ps : List Name) (d : Declaration) : Option FamilyIdentity := do
  let .indDecl cs np := d | none
  let [cv] := cs.filterMap (fun ci => match ci with
    | .indInfo cv _ => some cv
    | _ => none) | none
  let entry (v : ConstantVal) : Option (Name × Expr) := do
    if v.levelParams.length != ps.length then none else
      some (v.name, v.type.instantiateLevelParams v.levelParams (ps.map .param))
  -- The export decoder keeps constructor order. Field counts and recursor
  -- records are checked by admission rather than compared as identity fields.
  let ctors := cs.filterMap fun ci => match ci with
    | .ctorInfo c n _ owner => some (c, n, owner)
    | _ => none
  let fields ← ctors.mapM fun (c, n, owner) =>
    if owner != cv.name || n != np then none else entry c
  return ⟨ps, np, ← entry cv, fields⟩

def compareBlock (label : String) (key : String) (d : Declaration) : IO Unit := do
  let some identity := familyRecord (.str .anonymous key)
    | throw <| IO.userError s!"no explicit identity for {key}"
  unless blockIdentity identity.levelParams d == some identity do
    throw <| IO.userError s!"{label}: {key} differs from its reserved family identity"
  -- The handwritten basis takes precedence over any copy in the generated cone.
  for tab in [NatData.families, StringData.families] do
    if let some generated := tab.lookup (.str .anonymous key) then
      unless blockIdentity generated.levelParams d == some generated do
        throw <| IO.userError s!"{label}: {key} differs from its generated family identity"

def readExport (path : String) : IO (List Declaration) := do
  let text ← IO.FS.readFile path
  let .ok parsed := Frontend.parseExportD text
    | throw <| IO.userError s!"could not parse {path}"
  return parsed.decls.toList

def compareAutoParam (label : String) (d : Declaration) : IO Unit := do
  let .defnDecl cv body _ := d
    | throw <| IO.userError s!"{label}: autoParam is not a definition"
  let [u] := cv.levelParams
    | throw <| IO.userError s!"{label}: autoParam does not have one universe"
  let slots := fun i => if i == 0 then some leanSyntaxName else none
  unless cv.name == autoParamName &&
      cv.type == namedTerm slots [u] (autoParamType 0) &&
      body == namedTerm slots [u] (autoParamBody 0) do
    throw <| IO.userError s!"{label}: autoParam differs from its complete reserved identity"

def syntaxMissingWitness (d : Declaration) : Bool := Id.run do
  let .indDecl cs np := d | return false
  if np != 0 then return false
  let some (.indInfo cv caps) := cs.find? (fun ci => ci.name == leanSyntaxName)
    | return false
  let some (.ctorInfo missing nP nF owner) :=
      cs.find? (fun ci => ci.name == leanSyntaxName.str "missing") | return false
  return cv.levelParams.isEmpty && caps.nparams == 0 && missing.levelParams.isEmpty &&
    nP == 0 && nF == 0 && owner == leanSyntaxName && missing.type == .const leanSyntaxName [] &&
    (cs.filter (fun ci => match ci with | .recInfo .. => true | _ => false)).length >
      (cs.filter (fun ci => match ci with | .indInfo .. => true | _ => false)).length

def main (paths : List String) : IO Unit := do
  let prelude :: paths := paths | throw <| IO.userError "missing con-leche prelude"
  let names := ["optParam", "outParam", "semiOutParam", "eagerReduce"]
  let families := ["Eq", "Nat", "Bool", "List", "Char", "String"]
  compareBlock "con-leche kernel pins" "Eq" (.indDecl [eqA, eqReflA] 2)
  compareBlock "con-leche kernel pins" "Nat" (.indDecl [natA, natZeroA, natSuccA] 0)
  let base ← readExport prelude
  let some (.axiomDecl qSound) := base.find? (fun d => d.names.contains quotSoundName)
    | throw <| IO.userError s!"{prelude}: missing Quot.sound axiom"
  unless quotPinHit .sound qSound &&
      record quotSoundName == some (.axiomDecl (quotPin .sound).toConstantVal) do
    throw <| IO.userError s!"{prelude}: Quot.sound differs from its reserved axiom record"
  for key in ["Eq", "Nat", "Bool"] do
    let some d := base.find? (fun d => d.names.contains (.str .anonymous key))
      | throw <| IO.userError s!"{prelude}: missing {key}"
    compareBlock prelude key d
  let mut seen := #[]
  let mut seenAutoParam := false
  let mut seenSyntaxWitness := false
  for path in paths do
    for d in ← readExport path do
      if d.names.contains autoParamName then
        compareAutoParam path d
        seenAutoParam := true
      if syntaxMissingWitness d then seenSyntaxWitness := true
      for key in names do
        if d.names.contains (.str .anonymous key) then
          unless record (.str .anonymous key) == some d do
            throw <| IO.userError s!"{path}: {key} differs from its reserved record"
          for tab in [NatData.points, StringData.points] do
            if let some generated := tab.lookup (.str .anonymous key) then
              let .definitionRecord cv rhs := generated
                | throw <| IO.userError s!"{path}: generated {key} is not a definition"
              let .defnDecl original value _ := d
                | throw <| IO.userError s!"{path}: exported {key} is not a definition"
              let us := cv.levelParams.map Level.param
              unless original.levelParams.length == us.length &&
                  original.atLps cv.levelParams == cv &&
                  value.instantiateLevelParams original.levelParams us == rhs do
                throw <| IO.userError s!"{path}: {key} differs from its generated point identity"
          seen := seen.push key
      for key in families do
        if d.names.contains (.str .anonymous key) then
          compareBlock path key d
          seen := seen.push key
  for key in names ++ families do
    unless seen.contains key do throw <| IO.userError s!"no export contains {key}"
  unless seenAutoParam do throw <| IO.userError "no export contains autoParam"
  unless seenSyntaxWitness do
    throw <| IO.userError "no export contains the nested Syntax.missing witness"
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
