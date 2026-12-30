#!/usr/bin/env python3
import argparse
import hashlib
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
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
challenge_paths = sorted(Path("challenges").glob("*.json"))
require(challenge_paths, "No comparator challenges found")
challenge_names = [path.stem for path in challenge_paths]
parser = argparse.ArgumentParser(
    description="Check the FV links and the Lean comparator challenges. Without a flag, run every "
                "check, including lake comparator: the highest level of assurance, run locally.")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--quick", action="store_true",
                  help="for development and CI: the shared checks, lake build of Spec and Proof, the "
                       "axiom check of the solution's and the registered proof-side theorems, and a "
                       "comparison of each challenge theorem's elaborated statement with the solution's. "
                       "That comparison is not the comparator: it does not check the definitions the "
                       "statements use in an isolated environment, and there is no kernel replay")
mode.add_argument("--prebuild", choices=["admission", "witnesses"],
                  help="prepare independent proof modules for CI, without running verification")
mode.add_argument("--challenge", choices=challenge_names,
                  help="run one comparator after all shared checks")
mode.add_argument("--proof-side", action="store_true",
                  help="check the registered proof-side theorems after all shared checks")
args = parser.parse_args()

# Record the sandbox and parallelism settings so a log shows which sandbox the checks used.
sandbox_name = os.environ.get("COMPARATOR_BWRAP", "bwrap")
print(json.dumps({"mode": f"prebuild {args.prebuild}" if args.prebuild else
                  "quick" if args.quick else "proof-side" if args.proof_side else
                  f"challenge {args.challenge}" if args.challenge else "full",
                  "COMPARATOR_BWRAP": os.environ.get("COMPARATOR_BWRAP"),
                  "sandbox": shutil.which(sandbox_name),
                  "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS")}), flush=True)

# Skip comments but retain strings and quotations. The string alternatives
# prevent comment markers inside a string from hiding the rest of the line.
lexical = re.compile(r'--[^\n]*|/-|«[^»]*»|\br(?P<hashes>#{0,})"[\s\S]*?"(?P=hashes)|"(?:\\.|[^"\\])*"')
block_comment = re.compile(r"/-|-/")

def source_without_comments(source):
    offset = 0
    kept = []
    while token := lexical.search(source, offset):
        kept.append(source[offset:token.start()])
        if token[0].startswith("--"):
            offset = token.end()
            kept.append(" " * len(token[0]))
        elif token[0] == "/-":
            depth, offset = 1, token.end()
            while depth and (marker := block_comment.search(source, offset)):
                depth += 1 if marker[0] == "/-" else -1
                offset = marker.end()
            # Keep malformed comment contents visible to the guard as well.
            if depth:
                return source
            kept.append(re.sub(r"[^\n]", " ", source[token.start():offset]))
        else:
            kept.append(token[0])
            offset = token.end()
    kept.append(source[offset:])
    return "".join(kept)

# Reject common forms of elaboration-time I/O and path escapes before using
# build outputs. This is a tripwire, not a sandbox for arbitrary metaprograms.
forbidden = re.compile(
    r"\b(?:include_str|include_bytes|readFile|readBinFile|writeFile|writeBinFile|"
    r"writeModule|saveModuleData|run_cmd|run_elab|run_meta|run_tac|"
    r"unsafeBaseIO|native_decide|evalExpr|currentDir|appDir|(?:builtin_)?initialize)\b"
    r"|#\s*eval\b|\b(?:FS|Process)\s*\.|\[\s*init\b"
    r"|\bIO\s*\.\s*(?:FS|Process)\b|\x22\.lake[/\\]"
    r"|(?<!\.)\.\.[/\\]|[\"']\.\.[\"']|\x22(?:/|~[/\\]|[A-Za-z]:[/\\])"
)
for directory in (Path("Spec"), Path("Proof")):
    require(not directory.is_symlink() and directory.is_dir(), f"Expected a local {directory}/")
    for path in sorted(directory.rglob("*")):
        require(not (path.is_symlink() and path.is_dir()), f"Symlinked directory under {directory}/: {path}")
        if path.suffix != ".lean":
            continue
        require(path.resolve().is_relative_to(root / directory), f"Source outside {directory}/: {path}")
        source = path.read_text()
        # A quoted qualified identifier spells the same API as an ordinary one.
        match = forbidden.search(source_without_comments(source).translate(str.maketrans("«»", "  ")))
        if match:
            line = source.count("\n", 0, match.start()) + 1
            sys.exit(f"{path}:{line}: forbidden elaboration-time I/O, command or path: {match.group()}")

# Pin the shared Rust rule sources, including every file the Spec term rules
# mirror by inspection, so that a change to one fails until the mirror is
# re-inspected. The nested arm is mirrored by the families of
# rule/nested_public/, pinned with their dispatch and bus contract, the bus
# builders generated from that contract (both contract.rs files; the kernel test
# the_bus_contract_is_declared_consistently byte-compares them with
# scripts/nested-public-contract.py --check) and the rule schemas the catalog
# compiles in (docs/nested-public/<family>.json: fields, rank and kind of every
# np- rule). Other files that shape rules are not pinned; fv/README.md lists
# them. The removed private compile/check/restore pipeline is no longer pinned;
# its transcription in Proof/Legacy is historical audit material, outside the
# trusted admission model.
nested_sources = {
    *(f"crates/vlean-circuit/src/rule/{name}.rs" for name in
      ("constructor", "family", "guard", "inductive", "natural", "order", "power",
       "product", "projection", "quotient", "separation", "shift", "simplify", "string",
       "structure")),
    *(f"crates/vlean-circuit/src/{name}.rs" for name in ("interface", "names", "rule", "store")),
    *(f"crates/vlean-circuit/src/rule/nested_public/{name}" for name in
      ("mod.rs", "contract.tsv", "shift.rs", "apps.rs", "occur.rs", "tele.rs", "level.rs",
       "header.rs", "view.rs", "infer.rs", "compare.rs", "walk.rs", "select.rs", "apart.rs",
       "classes.rs", "generator.rs", "recursor.rs", "iota.rs", "tables.rs", "seal.rs",
       "contract.rs")),
    "crates/vlean-refcheck/src/structural/nested_public/contract.rs",
    *(f"docs/nested-public/{family}.json" for family in
      ("shift", "apps", "occur", "tele", "level", "header", "view", "infer", "compare", "walk",
       "classes", "generator", "select", "apart", "recursor", "iota", "tables", "seal")),
}
pins = read_json(root / "nested-rule-sources.json")
require(set(pins) == nested_sources, "Unexpected nested rule source pin members")
for source, digest in pins.items():
    actual = hashlib.sha256((root.parent / source).read_bytes()).hexdigest()
    require(actual == digest, f"Nested rule source changed and needs review: {source}")

# The expression interpreter and the recursive verifier boundary were inspected
# against these revisions. The key alone does not determine verifier semantics.
rust_packages = tomllib.loads((root.parent / "Cargo.lock").read_text())["package"]
for name, revision in {
    "openvm-stark-backend": "a6b4761ad9a098f3a166740d22ad60b96400cd65",
    "openvm-recursion-circuit": "df4e8c5cce33b31e103be78856a6cc66ed08e410",
}.items():
    require([pkg.get("source", "").split("#")[-1] for pkg in rust_packages if pkg["name"] == name]
            == [revision], f"{name} changed, review J0 semantics")
evaluator = root.parent / "crates/vlean-prove/src/kernel/interactions.rs"
require(hashlib.sha256(evaluator.read_bytes()).hexdigest() ==
        "664e3bdd01f5b810614243346331a2cd5f0c9477da9253f332a0e06fcf0bd8af",
        "Review the J0 reference evaluator")
for relative, expected in {
    "root.rs": "dd085371763175d53c8cb663eaa21930682c9e81d461a18e8be0d2601f397f39",
    "root/metadata.rs": "27f17ef108acd6e3850403bbfae1d9f5805193ff88584b09605835cff78c88dc",
}.items():
    source = root.parent / "crates/vlean-join/src" / relative
    require(hashlib.sha256(source.read_bytes()).hexdigest() == expected,
            f"Review native root verification against Spec.EndToEnd: {relative}")
# Require reinspection if a source covered by the tagged K audit changes.
# The separate full audit also rebuilds three instrumented copies of the key.
subprocess.run([sys.executable, "check_k_provenance.py", "--inputs-only"], check=True)

require(list(root.glob("lakefile.*")) == [root / "lakefile.toml"], "Expected only lakefile.toml")
require(Path("lean-toolchain").read_bytes() == b"leanprover/lean4:v4.36.0\n", "Unexpected lean-toolchain")
package = tomllib.loads(Path("lakefile.toml").read_text())
require(package == {
    "name": "vlean-fv", "defaultTargets": ["Spec", "Proof"],
    "lean_lib": [{"name": n, "globs": [n + ".+"]} for n in ("Spec", "Proof")],
    "require": [
        {"name": "con-leche", "git": "https://github.com/leanprover/con-leche",
         "rev": "f619b39396be03e2a51ee96aa9ff20f9df6f3b78"},
        {"name": "VCVio", "git": "https://github.com/Verified-zkEVM/VCVio",
         "rev": "8781becff83faa559bfd1f1abf376d6e3ecd8f2d"},
    ],
}, "Unexpected lakefile.toml configuration")
# Pin the complete Lake resolution, including VCVio's transitive dependencies,
# before asking Lake to load any of their configuration files.
manifest = Path("lake-manifest.json")
require(hashlib.sha256(manifest.read_bytes()).hexdigest() ==
        "9519056a68d00a77df35f2791c31f8f8eba1331ef67b31c202dd7ecac7250ae3",
        "Unexpected lake-manifest.json configuration")
packages = root / ".lake/packages"
dep = packages / "con-leche"
revisions = {packages / p["name"].strip("«»"): p["rev"] for p in read_json(manifest)["packages"]}

def check_checkout(*, allow_missing=False):
    for directory, rev in revisions.items():
        if allow_missing and not directory.exists():
            continue
        git = ["git", "-C", directory]
        require(subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() == rev,
                f"Expected {directory.name} at the pinned revision")
        require(not subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=all"]),
                f"Expected a clean {directory.name} checkout")

check_checkout(allow_missing=True)
src_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_SRC_PATH"], text=True).rstrip("\n")
check_checkout()  # Lake can fetch the pins on the first run.
toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()).resolve()
# Lake advertises auxiliary search roots, but only library sources may enter the closure below.
allowed = {root, *revisions, dep / "tests", dep / "whitepaper", toolchain / "src/lean/lake",
           packages / "PolyFun/scripts", packages / "VCVio/scripts"}
require(all(p and Path(p).resolve() in allowed for p in src_path.split(os.pathsep)),
        "Unexpected directory in LEAN_SRC_PATH")

configs = {p: read_json(p) for p in challenge_paths}
modules = {".".join(p.with_suffix("").parts): p for p in Path("Spec").rglob("*.lean")}
j0_reference = Path("Proof/J0/Reference")
e2e_challenge = "Proof.EndToEnd.Reference.Challenge"
e2e_solution = "Proof.EndToEnd.Static.Validated"
e2e_theorems = ["VLean.EndToEnd.production_sound"]
for path, cfg in configs.items():
    require(set(cfg) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"},
            f"{path}: unexpected challenge configuration keys")
    module = cfg["challenge_module"]
    if path.stem == "end-to-end":
        require(module == e2e_challenge and cfg["solution_module"] == e2e_solution
                and cfg["theorem_names"] == e2e_theorems,
                "Expected the 124-bit linear bound for production soundness")
    else:
        require(module in modules, f"{path}: expected a module under Spec.")
    require(cfg["solution_module"].startswith("Proof."), f"{path}: solution_module must start with Proof.")
    require(isinstance(cfg["permitted_axioms"], list) and
            set(cfg["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"},
            f"{path}: unexpected permitted_axioms")
covered = {cfg["challenge_module"] for cfg in configs.values()}
require(e2e_challenge in covered, "Missing end-to-end comparator check")
for module, source in modules.items():
    if source.name == "Challenge.lean":
        require(module in covered, f"Missing comparator configuration for {module}")

require(all(p.resolve().is_relative_to(root / "Spec") for p in modules.values()),
        "Expected trusted sources under Spec/")
pending = [modules[module] for module in sorted(covered - {e2e_challenge})]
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

# The production challenge uses these three J0 inputs. Keep their imports
# restricted to each other, the SWIRL interpreter and Init.
reference_files = {j0_reference / f"{name}.lean" for name in ("Boundary", "Join", "Generated")}
require(set(j0_reference.rglob("*.lean")) == reference_files, "Unexpected J0 reference files")
reference_imports = {root / path for path in reference_files} | {
    root / "Spec/Swirl/Expr.lean", toolchain / "src/lean/Init.lean"}
for source in reference_files:
    require(source.resolve() == root / source, f"Unexpected J0 reference path: {source}")
    for line in source_imports(source):
        require(Path(line).resolve() in reference_imports, f"Unexpected import from {source}: {line}")

# Only the general end-to-end game can import VCVio.
goal = modules["Spec.EndToEnd"].resolve()
standalone = {path.resolve() for name, path in modules.items()
              if name == "Spec.EndToEnd" or name.startswith("Spec.EndToEnd.")}
require(standalone.isdisjoint(seen), "Term admission must stay independent of the end-to-end game")
sampler = packages / "VCVio/VCVio/OracleComp/Constructions/SampleableType/Basic.lean"
# Walk the goal independently, even where it shares sources with a challenge.
# No generated key may enter the general circuit semantics. Generated keys
# can import the pure SWIRL interfaces without pulling in the oracle library.
pure_swirl = {path.resolve() for name, path in modules.items() if name.startswith("Spec.Swirl.")}
pending = [goal]
visited = set()
external = set()
while pending:
    source = pending.pop()
    if source in visited:
        continue
    visited.add(source)
    allowed_spec = pure_swirl if source in pure_swirl else standalone | pure_swirl
    for line in source_imports(source):
        path = Path(line).resolve()
        if path.is_relative_to(root / "Spec"):
            require(path in allowed_spec, f"Unexpected import from {source}: {path}")
            pending.append(path)
        elif path not in seen:
            require(source in standalone, f"External dependency of pure SWIRL: {path}")
            external.add(path)
require(external == {sampler},
        "Expected only the pinned VCVio sampler outside the checked closure for Spec.EndToEnd")
seen.update(visited)
unreachable = sorted(str(path) for path in modules.values() if path.resolve() not in seen)
require(not unreachable, f"Trusted sources outside the challenge import closure: {', '.join(unreachable)}")

# The end-to-end reference fixes the decoder, four exports, setup and consumer.
# Follow its actual imports, stopping at the audited Spec and pinned library
# inputs. Neither the solution nor a different challenge can supply a definition.
e2e_files = {root / "Proof" / (name + ".lean") for name in (
    "EndToEnd/Reference/Challenge", "EndToEnd/Reference/System", "EndToEnd/Reference/Recursive",
    "EndToEnd/Encoder", "EndToEnd/Encoder/Term", "EndToEnd/Encoder/Declaration",
    "EndToEnd/Encoder/Permissions", "EndToEnd/Encoder/Annotations",
    "J/Generated", "J0/Encoding", "J0/Reference/Boundary", "J0/Reference/Generated",
    "J0/Reference/Join", "L/Generated", "K/Encoding", "K/Generated", "K/CandidateSlots",
    "K/Setup", "K/SetupData", *(f"K/Data{i}" for i in range(16)),
)}
e2e_inputs = {
    toolchain / "src/lean/Init.lean",
    *(root / "Spec" / (name + ".lean") for name in (
        "EndToEnd", "EndToEnd/Oracle", "Swirl/Expr", "Swirl/Recursive",
        "ArithmeticCertificate/Data", "StringCertificate/Data")),
    *(dep / "ConLeche" / (name + ".lean") for name in (
        "Cached/Decls", "Kernel/Basis", "Kernel/Env", "Kernel/StdAxioms")),
}
pending = [root / "Proof/EndToEnd/Reference/Challenge.lean"]
reviewed = set()
while pending:
    source = pending.pop()
    if source in reviewed:
        continue
    require(source in e2e_files and source.resolve() == source,
            f"Unexpected end-to-end reference source: {source}")
    reviewed.add(source)
    for line in source_imports(source):
        path = Path(line).resolve()
        if path not in e2e_inputs:
            pending.append(path)
require(reviewed == e2e_files, f"Unused end-to-end reference files: {e2e_files - reviewed}")

# These two proof trees only need Lean and con-leche. Build them on separate
# runners before --quick, which still checks every link and builds both libraries.
if args.prebuild:
    if args.prebuild == "admission":
        subprocess.run(["lake", "build", "Proof.TermAdmission.Solution"], check=True)
    else:
        subprocess.run(["lake", "build", "Proof.EndToEnd.Prelude.Run",
                        "Proof.Families.NestedPublicWitnessHistories",
                        "Proof.Families.NestedLayersWitness", "Proof.Families.NestedRoseBlockCert",
                        "Proof.Families.NestedRoseLiteralTyping"], check=True)
        # Keep the large Rose witness out of the parallel build.
        subprocess.run(["lake", "build", "Proof.Families.NestedRoseLiteralPass"], check=True,
                       env={**os.environ, "LEAN_NUM_THREADS": "1"})
    check_checkout()
    sys.exit(0)

j0_export = ["cargo", "run", "--locked", "--release", "--quiet", "-p", "vlean-join",
             "--example", "export_j0_vk"]
require(subprocess.check_output(j0_export, cwd=root.parent) == Path("Proof/J0/Reference/Generated.lean").read_bytes(),
        "J0 verifying key export differs from Proof/J0/Reference/Generated.lean")
require(subprocess.check_output([*j0_export, "--", "--recursive"], cwd=root.parent) ==
        Path("Proof/J/Generated.lean").read_bytes(),
        "Recursive join export differs from Proof/J/Generated.lean")
require(subprocess.check_output([*j0_export, "--", "--link"], cwd=root.parent) ==
        Path("Proof/L/Generated.lean").read_bytes(),
        "Link export differs from Proof/L/Generated.lean")
with tempfile.TemporaryDirectory() as output:
    subprocess.run([*j0_export, "--", "--kernel", output], cwd=root.parent, check=True)
    kernel_files = {"Generated.lean", "CandidateSlots.lean", "LiteralInventory.md",
                    *(f"Data{i}.lean" for i in range(16))}
    require({path.name for path in Path(output).iterdir()} == kernel_files,
            "Unexpected kernel key export inventory")
    for name in sorted(kernel_files):
        require((Path(output) / name).read_bytes() == (Path("Proof/K") / name).read_bytes(),
                f"Kernel export differs from Proof/K/{name}")

# GitHub's six-hour job limit includes the cold build of VCVio's dependencies.
# Fetch only the upstream Mathlib closure used by its probability theory.
# "get-" downloads without unpacking. Pin the complete archive set before any
# of its code enters Lake's build tree. See README.md for the source rebuild.
hosted_quick = args.quick and os.environ.get("GITHUB_ACTIONS") == "true"
if hosted_quick:
    with tempfile.TemporaryDirectory() as cache:
        env = {**os.environ, "MATHLIB_CACHE_DIR": cache}
        subprocess.run(["lake", "exe", "cache", "get-", "--cache-from=master",
                        "Mathlib.MeasureTheory.Measure.ProbabilityMeasure"], env=env, check=True)
        digest = hashlib.sha256()
        archives = sorted(Path(cache).iterdir())
        for archive in archives:
            require(archive.is_file() and re.fullmatch(r"[0-9a-f]{16}\.ltar", archive.name),
                    f"Unexpected Mathlib cache entry: {archive.name}")
            digest.update(archive.name.encode("ascii") + b"\0")
            digest.update(hashlib.sha256(archive.read_bytes()).digest())
        require(digest.hexdigest() == "2a76512a7026dabd9982dcebd5b4c7245361ff8e13a9a20e3cd117bf922dc589",
                "Incomplete or changed Mathlib archives. Check the release against a source build.")
        print(f"Verified {len(archives)} pinned Mathlib archives", flush=True)
        subprocess.run(["lake", "exe", "cache", "unpack"], env=env, check=True)
    check_checkout()

subprocess.run(["lake", "build", "Spec", "Proof.J.Generated", "Proof.L.Generated"], check=True)
for flag, mode in [("--samples", []), ("--recursive-samples", ["--recursive"]),
                   ("--link-samples", ["--link"])]:
    samples = subprocess.check_output([*j0_export, "--", flag], cwd=root.parent)
    subprocess.run(["lake", "env", "lean", "--run", "CheckJ0.lean", *mode],
                   input=samples, check=True)
root_samples = subprocess.check_output([*j0_export, "--", "--root-samples"], cwd=root.parent)
subprocess.run(["lake", "env", "lean", "--run", "CheckRoot.lean"], input=root_samples, check=True)
subprocess.run(["lake", "build", "Proof.K.Check"], check=True)
subprocess.run(["lake", "env", "lean", "--run", "Proof/K/Check.lean"], check=True)
with tempfile.TemporaryDirectory() as output:
    data = Path(output) / "SetupData.lean"
    oracle = Path(output) / "oracle-rows"
    subprocess.run(["cargo", "run", "--locked", "--release", "--quiet", "-p", "vlean-verify",
                    "--features", "setup-trace", "--example", "export_k_setup", "--", data, oracle],
                   cwd=root.parent, check=True)
    require(data.read_bytes() == Path("Proof/K/SetupData.lean").read_bytes(),
            "Kernel setup replay differs from Proof/K/SetupData.lean")
    subprocess.run(["lake", "build", "Proof.K.Setup"], check=True)
    subprocess.run(["lake", "env", "lean", "--run", "CheckKSetup.lean", oracle], check=True)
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
annotations = subprocess.check_output([
    "lake", "env", "lean", "--load-dynlib=" + native, "--run", "GenerateCertificatePrelude.lean",
    "--annotations", fixtures / "NatArithmetic.ndjson", fixtures / "LiteralAdmission.ndjson",
    fixtures / "KernelNames.ndjson",
])
require(annotations == Path("Proof/EndToEnd/Encoder/Annotations.lean").read_bytes(),
        "Consumer annotation records differ from the reference exports")
subprocess.run(["lake", "build", "Proof.EndToEnd.Encoder"], check=True)
subprocess.run([
    "lake", "env", "lean", "--load-dynlib=" + native, "--run", "CheckEncoderPins.lean",
    fixtures / "NatArithmetic.ndjson", fixtures / "Step6String.ndjson", fixtures / "KernelNames.ndjson",
], check=True)
# The headline's `accepted` hypothesis, evaluated by the compiler, not the kernel.
marker = "string certificate prelude accepted"
certificate_check = subprocess.check_output(
    ["lake", "env", "lean", "--load-dynlib=" + native, "--run", "/dev/stdin"], text=True, input=f"""
import Spec.StringCertificate.Accepted
open VLean.TermAdmission.StringCertificate

def main : IO Unit := do
  unless @decide Accepted (inferInstanceAs (Decidable (run.isOk = true))) do
    throw (IO.userError "con-leche rejected the string certificate prelude")
  IO.println "{marker}"
""")
require(certificate_check == marker + "\n", "Unexpected string certificate check output")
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

def check_proof_theorems(extra, sandboxed):
    # Former challenge theorems, the coverage totality, controls and witnesses. They are ordinary
    # proof-side theorems, not comparator statement holes: each must exist, build and use only the
    # permitted axioms.
    theorems = {
        "Proof.EndToEnd.Admission": [
            "VLean.EndToEnd.HasModel.of_subset",
            "VLean.EndToEnd.falseClaim_translation",
            "VLean.EndToEnd.falseClaim_admitted",
            "VLean.EndToEnd.falseClaim_declaresFalse",
            "VLean.EndToEnd.falseClaim_hasModel",
        ],
        "Proof.EndToEnd.Execution": [
            "VLean.EndToEnd.simulateQ_forward_run",
            "VLean.EndToEnd.simulateQ_forward_subset",
        ],
        "Proof.EndToEnd.CircuitExecution": [
            "VLean.EndToEnd.provider_run",
            "VLean.EndToEnd.providers_of_mem_support",
            "VLean.EndToEnd.checkCircuit_of_mem_support",
            "VLean.EndToEnd.checkRecursive_of_mem_support",
        ],
        "Proof.EndToEnd.Tree": [
            "VLean.EndToEnd.compatible_eq_true_iff",
            "VLean.EndToEnd.checkParent_of_mem_support",
            "VLean.EndToEnd.checkTree_of_mem_support",
        ],
        "Proof.EndToEnd.Opening.Setup": [
            "VLean.EndToEnd.compress_logged_of_mem_support",
            "VLean.EndToEnd.prepare_logged_of_mem_support",
        ],
        "Proof.EndToEnd.Opening": [
            "VLean.EndToEnd.openPath_fold_of_mem_support",
            "VLean.EndToEnd.openRoot_of_mem_support",
        ],
        "Proof.EndToEnd.Counting": [
            "VLean.EndToEnd.Exposure.stepBound",
        ],
        "Proof.EndToEnd.Program": [
            "VLean.EndToEnd.Exposure.programBound_of_stepBound",
            "VLean.EndToEnd.Exposure.taggedRun_bound",
        ],
        "Proof.EndToEnd.Reduction": [
            "VLean.EndToEnd.simulate_program",
            "VLean.EndToEnd.experiment_checked",
            "VLean.EndToEnd.experiment_hasModel",
            "VLean.EndToEnd.game_bound",
            "VLean.EndToEnd.soundness_of_acceptance",
        ],
        "Proof.EndToEnd.Setup": [
            "VLean.EndToEnd.concrete_preHash_injective",
            "VLean.EndToEnd.Prepared.distinct",
            "VLean.EndToEnd.prepared_of_mem_support",
        ],
        "Proof.EndToEnd.KernelChild": [
            "VLean.EndToEnd.kernel_shapes_of_decode",
            "VLean.EndToEnd.kernel_frame",
            "VLean.EndToEnd.kernel_child_frame",
            "VLean.EndToEnd.kernel_witness_of_authenticated",
            "VLean.EndToEnd.link_of_checked",
        ],
        "Proof.EndToEnd.Joins": [
            "VLean.EndToEnd.joinsPreserve_of_linksPreserve",
        ],
        "Proof.EndToEnd.Links": [
            "VLean.EndToEnd.Prepared.linkSetup",
            "VLean.EndToEnd.linksPreserve_of_batchesPreserve",
            "VLean.EndToEnd.derived_batches",
        ],
        "Proof.EndToEnd.Production": [
            "VLean.EndToEnd.Prepared.exportsLogged",
            "VLean.EndToEnd.kernelEvidence_of_experiment",
            "VLean.EndToEnd.kernelEvidence_bound",
        ],
        "Proof.K.Derivation": [
            "VLean.K.KeyChecks.candidate",
            "VLean.K.KeyChecks.compressBus",
            "VLean.K.checkedBatch_of_rows",
            "VLean.K.CheckedBatch.imported",
            "VLean.K.CheckedBatch.export_request",
            "VLean.K.derived_induction",
        ],
        "Proof.EndToEnd.EncodingExecution": [
            "VLean.EndToEnd.Encoder.executeObject_logged",
            "VLean.EndToEnd.Encoder.execute_logged",
        ],
        "Proof.EndToEnd.EncodingSchedule": [
            "VLean.EndToEnd.Encoder.claimProgram_resolvedBuild",
            "VLean.EndToEnd.Encoder.claimProgram_wellFormed",
            "VLean.EndToEnd.Encoder.theoremHashes_suffix",
            "VLean.EndToEnd.Encoder.claimProgram_theoremEntries",
        ],
        "Proof.EndToEnd.Encoding": [
            "VLean.EndToEnd.Encoder.encode_logged_of_mem_support",
            "VLean.EndToEnd.Encoder.ClaimExecution.reference_logged",
            "VLean.EndToEnd.Encoder.ClaimExecution.theorem_preimages",
            "VLean.EndToEnd.EncodedCore.claim_execution",
        ],
        "Proof.K.Entries": [
            "VLean.K.Entry.unique",
            "VLean.K.Backed.read",
            "VLean.K.derived_backed",
        ],
        "Proof.K.ExportCore.Inventory": [
            "VLean.K.ExportCore.inventory_at",
        ],
        "Proof.K.ExportCore.Routing": [
            "VLean.K.ExportCore.provider_live",
            "VLean.K.ExportCore.provider_of_request",
        ],
        "Proof.K.ExportCore.SetupReplay": [
            "VLean.K.ExportCore.root_digest",
            "VLean.K.ExportCore.layout_checked",
            "VLean.K.ExportCore.SetupLogged.of_replay",
        ],
        "Proof.K.ExportCore.Execution": [
            "VLean.K.ExportCore.setupReplay_of_mem_support",
            "VLean.K.ExportCore.setupLogged_of_mem_support",
        ],
        "Proof.K.ExportCore.Static": [
            "VLean.K.ExportCore.theorem_route",
        ],
        "Proof.K.ExportCore": [
            "VLean.K.ExportCore.Route.opens_of_row",
            "VLean.K.ExportCore.logged_seedStep",
            "VLean.K.ExportCore.logged_rowStep",
            "VLean.K.ExportCore.ProviderRow.core_hash",
            "VLean.K.ExportCore.coreRequestsLogged_of_evaluate",
            "VLean.K.ExportCore.coreRequestsLogged_of_checked",
        ],
        "Proof.K.Range.Provider": [
            "VLean.K.Range.providers_of_match",
            "VLean.K.Range.provider_row_index",
            "VLean.K.Range.provider_table",
        ],
        "Proof.K.Range.Counts": [
            "VLean.K.Range.requestCountBit_sound",
        ],
        "Proof.K.Range.Lookup": [
            "VLean.K.Range.unit_lookup",
            "VLean.K.Range.lookupBounds_of_checked",
        ],
        "Proof.K.Range.Arithmetic": [
            "VLean.K.Range.recombine28",
            "VLean.K.Range.lt28",
        ],
        "Proof.K.Range.Comparison": [
            "VLean.K.Range.split_of_row",
            "VLean.K.Range.evaluated_row",
            "VLean.K.Range.strictDifferenceMatches_sound",
            "VLean.K.Range.strict_of_row",
            "VLean.K.Range.split_of_checked",
            "VLean.K.Range.strict_of_checked_difference",
            "VLean.K.Range.strict_of_checked",
        ],
        "Proof.K.Range.Inventory": [
            "VLean.K.Range.high_split_of_inventory",
            "VLean.K.Range.exportNode_left_lt_count",
        ],
        "Proof.EndToEnd.Target": [
            "VLean.EndToEnd.statementOpening_of_encoded",
            "VLean.EndToEnd.StatementOpening.headers",
            "VLean.EndToEnd.targetRow_of_kernelEvidence",
            "VLean.EndToEnd.targetRow_bound",
        ],
        "Proof.EndToEnd.PermissionsLogged": [
            "VLean.EndToEnd.Encoder.permission_logged",
            "VLean.EndToEnd.Encoder.permissions_logged",
        ],
        "Proof.K.Load.Composition": [
            "VLean.K.decodeAirs_length",
            "VLean.K.AirBlockValid.append",
            "VLean.K.Generated.decodeCircuit_isSome_of_each",
        ],
        "Proof.K.Load.Header": [
            "VLean.K.Generated.candidateAir244_header",
        ],
        "Proof.K.Load.Prototype": [
            "VLean.K.Generated.candidateAir0",
            "VLean.K.Generated.candidateAir3",
        ],
        "Proof.K.Load.Varint": [
            "VLean.K.Load.scanNat_append",
            "VLean.K.Load.readNat_run_eq_scanNat",
            "VLean.K.Load.readNat_run_of_prefix",
        ],
        "Proof.K.BlockExport": [
            "VLean.K.ExportCore.ProviderRow.block_address_opening",
            "VLean.K.ExportCore.ProviderRow.block_address_ne_theorem",
        ],
        "Proof.K.Point.Admission": [
            "VLean.K.ExportCore.ActiveRow.theorem_admission_requests",
        ],
        "Proof.K.Point.Active": [
            "VLean.K.Slot.SourceRow.active",
            "VLean.K.ExportCore.ActiveRow.theorem_pointStep",
            "VLean.K.ExportCore.ActiveRow.pointStep",
        ],
        "Proof.K.Point.Opening": [
            "VLean.K.ExportCore.ProviderRow.active",
            "VLean.K.Point.emit_checked",
            "VLean.K.ExportCore.ProviderRow.theorem_air_of_info",
            "VLean.K.ExportCore.ActiveRow.theorem_address",
            "VLean.K.ExportCore.ProviderRow.theorem_preimages",
            "VLean.K.ExportCore.ProviderRow.theorem_of_info",
        ],
        "Proof.K.Point.Inventory": [
            "VLean.K.Point.interaction_at",
            "VLean.K.Point.zero_mem",
        ],
        "Proof.EndToEnd.ModelTransfer": [
            "VLean.EndToEnd.HasModel.of_matchedHistory",
        ],
        "Proof.EndToEnd.ModelTransfer.Constant": [
            "VLean.EndToEnd.modelOf_eraseModelMetadata",
            "VLean.EndToEnd.ConstantMatch.modelOf_iff",
        ],
        "Proof.EndToEnd.ModelTransfer.False": [
            "VLean.EndToEnd.rawFalseClaim_constants",
            "VLean.EndToEnd.rawFalseClaimAt_matched",
            "VLean.EndToEnd.rawFalseClaim_not_subset",
            "VLean.EndToEnd.rawFalseClaimAt_hasModel",
            "VLean.EndToEnd.rawFalseClaim_hasModel",
        ],
        "Proof.EndToEnd.TheoremRow": [
            "VLean.EndToEnd.StatementOpening.admission",
            "VLean.EndToEnd.theoremRow_of_kernelEvidence",
            "VLean.EndToEnd.theoremRow_bound",
        ],
        "Proof.K.Providers": [
            "VLean.K.ValidProviders.preserves",
        ],
        "Proof.EndToEnd.Interpretation": [
            "VLean.EndToEnd.KernelEvidence.hasModel",
            "VLean.EndToEnd.soundness_of_interpretation",
        ],
        "Proof.K.Ranks.Admission": [
            "VLean.K.Ranks.descent_of_row",
            "VLean.K.ExportCore.ActiveRow.theorem_admission_rank_descent",
        ],
        "Proof.K.Ranks.Provider": [
            "VLean.K.Ranks.provider_rank_lt",
            "VLean.K.Ranks.MatchedProvider.rank_lt",
        ],
        "Proof.K.JudgmentRouting": [
            "VLean.K.Point.TheoremAdmissionRequests.judgment_providers",
            "VLean.K.ExportCore.ProviderRow.theorem_admission_providers",
        ],
        "Proof.K.JudgmentRouting.Inventory": [
            "VLean.K.JudgmentRouting.inventory_at",
            "VLean.K.JudgmentRouting.provider_live",
        ],
        "Proof.K.JudgmentRouting.Routing": [
            "VLean.K.JudgmentRouting.provider_of_request",
        ],
        "Proof.K.Point.Ranked": [
            "VLean.K.JudgmentRouting.HasProvider.matched",
            "VLean.K.Point.TheoremAdmissionProviders.matched",
        ],
        "Proof.K.Stores": [
            "VLean.K.Point.TheoremAdmissionRequests.store_rows",
        ],
        "Proof.K.Stores.Rows": [
            "VLean.K.Stores.live_of_off",
            "VLean.K.Stores.lookupMessage_of_evaluate",
            "VLean.K.Stores.lookup_of_evaluate",
        ],
        "Proof.K.Stores.Order": [
            "VLean.K.Stores.ReadAt.unique",
            "VLean.K.Stores.ReadAt.sequence_bound",
            "VLean.K.Stores.lookup_agree",
        ],
        "Proof.K.Stores.Range": [
            "VLean.K.Stores.rangeBounds_of_evaluate",
        ],
        "Proof.K.Stores.Inventory": [
            "VLean.K.Stores.Store.listed",
            "VLean.K.Stores.shape_of_inventory",
            "VLean.K.Stores.route_of_inventory",
        ],
        "Proof.K.Stores.Local": [
            "VLean.K.Stores.match_local",
            "VLean.K.Stores.event_origin",
        ],
        "Proof.K.Point.Term": [
            "VLean.K.Point.TheoremAdmissionProviders.pointStep",
            "VLean.K.Point.standard_theorem",
        ],
        "Proof.EndToEnd.TargetFields": [
            "VLean.EndToEnd.Encoder.claimProgram_target",
            "VLean.EndToEnd.TargetColumns.fields",
        ],
        "Proof.EndToEnd.PointHistory": [
            "VLean.EndToEnd.matchPublishedTheorem",
            "VLean.EndToEnd.TargetColumns.admits",
            "VLean.EndToEnd.TargetColumns.matchTarget",
            "VLean.EndToEnd.TargetColumns.matched",
        ],
        "Proof.EndToEnd.EncoderWitness": [
            "VLean.EndToEnd.encode_succeeds",
            "VLean.EndToEnd.rawFalseClaim_encodes",
            "VLean.EndToEnd.rawFalseClaim_run",
        ],
        "Proof.K.Judgment.CheckLeaves": [
            "VLean.K.Judgment.typing_of_leaf",
            "VLean.K.Judgment.check_of_leaf",
        ],
        "Proof.K.Judgment.Induction": [
            "VLean.K.Point.Below.mono",
            "VLean.K.Judgment.below_of_rows",
        ],
        "Proof.K.Judgment.Setup": [
            "VLean.K.Judgment.Setup.of_replay",
        ],
        "Proof.K.Judgment.Boundary": [
            "VLean.K.Judgment.Opens.unique",
            "VLean.K.Judgment.Layout.opening",
        ],
        "Proof.K.Judgment.Import": [
            "VLean.K.Judgment.Layout.imported",
            "VLean.K.Judgment.import_of_provider",
        ],
        "Proof.K.Expressions.Read": [
            "VLean.K.Expressions.Batch.rowAt_eq",
            "VLean.K.Expressions.Batch.read_at",
            "VLean.K.Expressions.Batch.read_sort",
        ],
        "Proof.K.Expressions.Shape": [
            "VLean.K.Expressions.Batch.childAt",
        ],
        "Proof.K.Expressions": [
            "VLean.K.Expressions.Batch.interpret_row",
            "VLean.K.Expressions.Batch.unit_attributes",
            "VLean.K.Expressions.Batch.exists_read",
        ],
        "Proof.K.Judgment.Export": [
            "VLean.K.Judgment.Layout.exported",
            "VLean.K.Judgment.export_of_provider",
        ],
        "Proof.K.Expressions.Reading": [
            "VLean.K.Expressions.Batch.readsSort",
            "VLean.K.Expressions.Batch.readsLeaves",
        ],
        "Proof.K.Judgment.Meaning": [
            "VLean.K.Judgment.defEq_import",
            "VLean.K.Judgment.Exported.meaning",
            "VLean.K.Judgment.Imported.holds",
            "VLean.K.Judgment.ImportMessage.check",
            "VLean.K.Judgment.ImportMessage.infer",
            "VLean.K.Judgment.ImportMessage.red",
            "VLean.K.Judgment.ImportMessage.defeq",
        ],
        "Proof.K.Slot.Routing": [
            "VLean.K.Slot.ProviderRow.airMem",
            "VLean.K.Slot.provider_of_request",
        ],
        "Proof.K.Slot.Closure": [
            "VLean.K.Slot.le_of_slack",
            "VLean.K.Slot.ClosedRecord.closed",
            "VLean.K.Slot.ProviderRow.closure",
            "VLean.K.Slot.closure_of_lookup",
        ],
        "Proof.K.Slot": [
            "VLean.K.Slot.theorem_slot_closure",
            "VLean.K.Slot.theorem_slot_closed",
            "VLean.K.Slot.closed_of_count",
            "VLean.K.Point.TheoremAdmissionRequests.slot_closed",
            "VLean.K.Point.TheoremAdmissionRequests.slot_closed_of_batch",
        ],
        "Proof.K.Expressions.Closure": [
            "VLean.K.CheckedBatch.expressionBatch",
            "VLean.K.Expressions.Batch.slotReading",
            "VLean.K.Point.TheoremAdmissionRequests.closed",
        ],
        "Proof.K.Judgment.Requests": [
            "VLean.K.Judgment.Routing.of_batch",
            "VLean.K.Judgment.Routing.ranked",
            "VLean.K.Judgment.Requested.holds",
            "VLean.K.Judgment.Exported.of_rows",
        ],
        "Proof.K.Judgment.InferCheck": [
            "VLean.K.Judgment.infer_of_check",
            "VLean.K.Judgment.infer_of_check_row",
        ],
        "Proof.K.Expressions.Digest": [
            "VLean.K.Expressions.blocks_of_absorb",
            "VLean.K.Expressions.Reads.unique",
            "VLean.K.Expressions.Reads.eq",
            "VLean.K.Expressions.Reads.step",
            "VLean.K.Expressions.Reads.app",
            "VLean.K.Expressions.Reads.lam",
            "VLean.K.Expressions.Reads.pi",
            "VLean.K.Expressions.Reads.letE",
            "VLean.K.Expressions.Reads.fvar",
            "VLean.K.Expressions.Reads.proj",
            "VLean.K.Expressions.Reads.const",
            "VLean.K.Expressions.Reads.bvar",
            "VLean.K.Expressions.Reads.sort",
            "VLean.K.Expressions.Reads.natLit",
            "VLean.K.Expressions.Reads.strLit",
        ],
        "Proof.K.Expressions.Constructor": [
            "VLean.K.Expressions.Batch.unit_constructor",
        ],
        "Proof.K.OpenExpr": [
            "VLean.K.OpenExpr.request_induction",
            "VLean.K.OpenExpr.meaning_of_request",
            "VLean.K.OpenExpr.meanings_of_operands",
            "VLean.K.OpenExpr.meanings_of_imported",
        ],
        "Proof.K.OpenExpr.Routing": [
            "VLean.K.OpenExpr.provider_of_request",
        ],
        "Proof.K.OpenExpr.Rows": [
            "VLean.K.OpenExpr.emit_request",
            "VLean.K.OpenExpr.split_difference",
            "VLean.K.OpenExpr.ProviderRow.facts",
        ],
        "Proof.K.OpenExpr.Descent": [
            "VLean.K.OpenExpr.RowFacts.child_descent",
            "VLean.K.OpenExpr.bound_of_request",
            "VLean.K.OpenExpr.RowFacts.child_obligation",
        ],
        "Proof.K.OpenExpr.Hash": [
            "VLean.K.OpenExpr.seeds_of_replay",
            "VLean.K.OpenExpr.ProviderRow.hash",
        ],
        "Proof.K.OpenExpr.Owner": [
            "VLean.K.OpenExpr.slot_rank_bound",
            "VLean.K.OpenExpr.RowFacts.owner_obligation",
        ],
        "Proof.K.OpenExpr.Execution": [
            "VLean.K.OpenExpr.meaning_of_checked_batch",
        ],
        "Proof.K.OpenExpr.Reading": [
            "VLean.K.OpenExpr.Meaning.reads",
            "VLean.K.OpenExpr.readsOperands",
        ],
        "Proof.K.Judgment.Batch": [
            "VLean.K.Judgment.storeFacts_of_batch",
            "VLean.K.Judgment.inst_of_batch",
            "VLean.K.Judgment.judgments_of_batch",
            "VLean.K.Judgment.judgments_masked",
        ],
        "Proof.EndToEnd.BatchAdmission": [
            "VLean.EndToEnd.StatementOpening.matched_of_batch",
        ],
        "Proof.K.Levels.Air": [
            "VLean.K.Levels.air_of_check",
            "VLean.K.Levels.candidate_of_decoded",
        ],
        "Proof.K.Levels.Row": [
            "VLean.K.Levels.zero_at",
            "VLean.K.Levels.equations_of_row",
        ],
        "Proof.K.Levels.Node": [
            "VLean.K.Levels.bounds_of_read",
            "VLean.K.Levels.node_of_read",
        ],
        "Proof.K.Levels.Read": [
            "VLean.K.Levels.decode_zero",
            "VLean.K.Levels.decode_param",
            "VLean.K.Levels.decode_succ",
            "VLean.K.Levels.decode_max",
            "VLean.K.Levels.decode_imax",
            "VLean.K.Levels.Flagged.stored",
            "VLean.K.Levels.Denotes.isZero_of_flag",
            "VLean.K.Levels.Interprets.agree",
            "VLean.K.Levels.interprets_of_nodes",
        ],
        "Proof.K.Levels": [
            "VLean.K.Levels.record_of_read",
            "VLean.K.Levels.rowAt_of_read",
            "VLean.K.Levels.read_interprets",
            "VLean.K.Levels.levels_of_evaluate",
            "VLean.K.Levels.Interprets.lookup",
            "VLean.K.Levels.theorem_admission_level_isZero",
        ],
        "Proof.K.Levels.Witness": [
            "VLean.K.Levels.Witness.accepted",
            "VLean.K.Levels.Witness.kinds",
            "VLean.K.Levels.Witness.lookups",
            "VLean.K.Levels.Witness.level_bus_balanced",
            "VLean.K.Levels.Witness.decoded",
            "VLean.K.Levels.Witness.flags",
            "VLean.K.Levels.Witness.interprets",
            "VLean.K.Levels.Witness.last_read",
            "VLean.K.Levels.Witness.last_isZero",
        ],
        "Proof.K.Arrays.Inventory": [
            "VLean.K.Arrays.checked",
        ],
        "Proof.K.Expressions.Air": [
            "VLean.K.Expressions.currentOnly_total",
            "VLean.K.Expressions.Checked.of_row",
            "VLean.K.Expressions.Batch.checkedStore",
            "VLean.K.Expressions.Batch.checkedRow",
            "VLean.K.Expressions.Checked.zeroAt",
            "VLean.K.Expressions.Checked.splitAt",
            "VLean.K.Expressions.Checked.requestAt",
            "VLean.K.Expressions.CheckedRow.selectorAt",
            "VLean.K.Expressions.CheckedRow.attributesBound",
        ],
        "Proof.EndToEnd.Context": [
            "VLean.EndToEnd.Encoder.Reachable.mem",
            "VLean.EndToEnd.Encoder.Reachable.declares",
            "VLean.EndToEnd.Encoder.Reachable.of_refers",
            "VLean.EndToEnd.Encoder.Reachable.of_dependsOn",
            "VLean.EndToEnd.Encoder.resolveClaim_resolved",
            "VLean.EndToEnd.Encoder.Resolved.mem_iff",
            "VLean.EndToEnd.Encoder.Resolved.context_iff",
            "VLean.EndToEnd.Encoder.Resolved.closed",
            "VLean.EndToEnd.Encoder.Resolved.root_fresh",
            "VLean.EndToEnd.Encoder.Resolved.dep_fresh",
            "VLean.EndToEnd.Encoder.Resolved.owner_unique",
            "VLean.EndToEnd.Encoder.Resolved.context_nodup",
            "VLean.EndToEnd.Encoder.Resolved.nodup",
            "VLean.EndToEnd.Encoder.Resolved.used",
            "VLean.EndToEnd.Encoder.Resolved.earlier_index",
            "VLean.EndToEnd.Encoder.Resolved.dependsOn_earlier",
            "VLean.EndToEnd.Encoder.Resolved.refers_declared",
            "VLean.EndToEnd.Encoder.Resolved.goal_iff",
            "VLean.EndToEnd.Encoder.Resolved.constant_reachable",
            "VLean.EndToEnd.Encoder.Resolved.constant_fresh",
            "VLean.EndToEnd.Encoder.Resolved.constant_unique",
            "VLean.EndToEnd.Encoder.Resolved.goal_unique",
            "VLean.EndToEnd.Encoder.Resolved.hasModel_iff",
            "VLean.EndToEnd.Encoder.claimProgram_resolved",
            "VLean.EndToEnd.Encoder.claimProgram_context_iff",
            "VLean.EndToEnd.Encoder.claimProgram_hasModel_iff",
            "VLean.EndToEnd.Encoder.ClaimExecution.resolved",
            "VLean.EndToEnd.Encoder.ClaimExecution.context_iff",
            "VLean.EndToEnd.Encoder.ClaimExecution.hasModel_iff",
            "VLean.EndToEnd.Encoder.resolveClaim_eq_none_of_unreachable",
            "VLean.EndToEnd.Encoder.claimProgram_eq_none_of_unreachable",
            "VLean.EndToEnd.Encoder.encode_eq_none_of_unreachable",
        ],
        "Proof.EndToEnd.Context.Witness": [
            "VLean.EndToEnd.Encoder.rawFalseClaim_resolves",
            "VLean.EndToEnd.Encoder.rawFalseClaim_resolved",
            "VLean.EndToEnd.Encoder.rawFalseClaim_encodes",
            "VLean.EndToEnd.Encoder.strayClaim_noModel",
            "VLean.EndToEnd.Encoder.strayClaim_reachable",
            "VLean.EndToEnd.Encoder.strayHeader_unreachable",
            "VLean.EndToEnd.Encoder.strayClaim_rejected",
            "VLean.EndToEnd.Encoder.strayClaim_not_encoded",
        ],
        "Proof.K.ClosedExpr.Routing": [
            "VLean.K.ClosedExpr.provider_of_request",
            "VLean.K.ClosedExpr.ProviderRow.expr",
            "VLean.K.ClosedExpr.ProviderRow.input",
            "VLean.K.ClosedExpr.ProviderRow.code",
        ],
        "Proof.K.ClosedExpr.Hash": [
            "VLean.K.ClosedExpr.seeds_of_replay",
            "VLean.K.ClosedExpr.ProviderRow.hash",
        ],
        "Proof.K.ClosedExpr.Literal": [
            "VLean.K.ClosedExpr.ProviderRow.literal_store",
        ],
        "Proof.K.ClosedExpr": [
            "VLean.K.ClosedExpr.ProviderRow.child_descent",
            "VLean.K.ClosedExpr.reads_of_request",
        ],
        "Proof.K.Arrays.Rows": [
            "VLean.K.Arrays.rowAt_eq",
            "VLean.K.Arrays.lookup",
            "VLean.K.Arrays.index_eq",
            "VLean.K.Arrays.id_bound",
            "VLean.K.Arrays.gate_eq",
            "VLean.K.Arrays.tag_bit",
            "VLean.K.Arrays.nil_gate",
            "VLean.K.Arrays.length_bound",
            "VLean.K.Arrays.length_eq",
            "VLean.K.Arrays.prefix_request",
            "VLean.K.Arrays.prefix_lt",
            "VLean.K.Arrays.read_nil",
            "VLean.K.Arrays.read_snoc",
            "VLean.K.Arrays.view",
        ],
        "Proof.K.Arrays.Levels": [
            "VLean.K.Arrays.levels",
            "VLean.K.Arrays.level_lpb",
            "VLean.K.Arrays.level_succ",
            "VLean.K.Arrays.fold_max_snoc",
            "VLean.K.Arrays.levels_lpb",
            "VLean.K.Arrays.agrees",
        ],
        "Proof.K.Arrays.Expressions": [
            "VLean.K.Arrays.entry_bounds",
            "VLean.K.Arrays.attributes",
            "VLean.K.Arrays.expression_array",
        ],
        "Proof.K.Structural": [
            "VLean.K.Structural.receive",
        ],
        "Proof.K.Arrays.Get": [
            "VLean.K.Arrays.indexed",
            "VLean.K.Arrays.get",
            "VLean.K.Arrays.lget",
        ],
        "Proof.K.LevelHash.Digest": [
            "VLean.K.LevelHash.Reads.eq",
            "VLean.K.LevelHash.Reads.zero",
            "VLean.K.LevelHash.Reads.param",
            "VLean.K.LevelHash.Reads.succ",
            "VLean.K.LevelHash.Reads.max",
            "VLean.K.LevelHash.Reads.imax",
            "VLean.K.LevelHash.ListOpening.eq",
            "VLean.K.LevelHash.ListOpening.nil",
            "VLean.K.LevelHash.ListOpening.snoc",
        ],
        "Proof.K.LevelHash.Routing": [
            "VLean.K.LevelHash.Provider.shape",
            "VLean.K.LevelHash.Provider.polynomial",
            "VLean.K.LevelHash.Provider.send",
            "VLean.K.LevelHash.provider_of_request",
        ],
        "Proof.K.LevelHash.Compression": [
            "VLean.K.LevelHash.scalar_logged",
            "VLean.K.LevelHash.row_logged",
            "VLean.K.LevelHash.seeds_of_replay",
            "VLean.K.LevelHash.Provider.level_hash",
        ],
        "Proof.K.LevelHash.Level": [
            "VLean.K.LevelHash.emit_levelChild",
            "VLean.K.LevelHash.level_reads_of_request",
        ],
        "Proof.K.LevelHash.Array": [
            "VLean.K.LevelHash.chain_opening_of_request",
            "VLean.K.LevelHash.levels_opening_of_request",
        ],
        "Proof.K.LevelHash": [
            "VLean.K.LevelHash.level_fields_agree",
            "VLean.K.LevelHash.level_fields_agree_of_evaluate",
            "VLean.K.LevelHash.referenceAgreement",
            "VLean.K.LevelHash.arrayStore_of_batch",
        ],
        "Proof.K.Judgment.Equality.Inventory": [
            "VLean.K.Judgment.Equality.provides",
            "VLean.K.Judgment.Equality.matches_at",
            "VLean.K.Judgment.Equality.Rule.header_zero",
            "VLean.K.Judgment.Equality.Rule.zero_mem",
            "VLean.K.Judgment.Equality.Rule.read_mem",
            "VLean.K.Judgment.Equality.Rule.rank_split",
            "VLean.K.Judgment.Equality.Rule.split_mem",
        ],
        "Proof.K.Judgment.Equality.Premises": [
            "VLean.K.Judgment.Equality.base",
            "VLean.K.Judgment.Equality.cols9",
            "VLean.K.Judgment.Equality.routed",
            "VLean.K.Judgment.Equality.Active.zero",
            "VLean.K.Judgment.Equality.Active.column",
            "VLean.K.Judgment.Equality.Active.send",
            "VLean.K.Judgment.Equality.Active.recordAt",
            "VLean.K.Judgment.Equality.Active.closed",
            "VLean.K.Judgment.Equality.Active.app",
            "VLean.K.Judgment.Equality.Active.sort",
            "VLean.K.Judgment.Equality.Active.norm",
            "VLean.K.Judgment.Equality.Active.shape",
            "VLean.K.Judgment.Equality.Active.gate",
            "VLean.K.Judgment.Equality.Active.child_lt",
            "VLean.K.Judgment.Equality.Active.defeq",
            "VLean.K.Judgment.Equality.Active.unlessSame",
            "VLean.K.Judgment.Equality.Active.red",
            "VLean.K.Judgment.Equality.opened",
        ],
        "Proof.K.Judgment.Equality.Symm": [
            "VLean.K.Judgment.Equality.defeq_of_symm",
        ],
        "Proof.K.Judgment.Equality.Red": [
            "VLean.K.Judgment.Equality.defeq_of_red",
        ],
        "Proof.K.Judgment.Equality.App": [
            "VLean.K.Judgment.Equality.defeq_of_app",
        ],
        "Proof.K.Judgment.Equality.Sort": [
            "VLean.K.Judgment.Equality.defeq_of_sort",
        ],
        "Proof.K.Judgment.Equality.Reading": [
            "VLean.K.Expressions.Batch.readsTerms",
        ],
        "Proof.K.Judgment.Equality": [
            "VLean.K.Judgment.Equality.defeq_of_rule",
        ],
        "Proof.K.Levels.Predicates": [
            "VLean.K.Levels.Predicates.zero_of_request",
            "VLean.K.Levels.Predicates.pos_of_request",
        ],
        "Proof.K.Address": [
            "VLean.K.Address.tied_sound",
            "VLean.K.Address.slot_of_match",
            "VLean.K.Address.slot_of_request",
            "VLean.K.Address.read_slot",
            "VLean.K.Address.read_address",
        ],
        "Proof.K.Judgment.Application.Eager": [
            "VLean.K.Judgment.Application.eagerPin_negative",
            "VLean.K.Judgment.Application.Active.notEager",
        ],
        "Proof.K.Judgment.Application.Stores": [
            "VLean.K.Judgment.Application.ExprRequest.fields",
            "VLean.K.Judgment.Application.Store.read_ctor",
            "VLean.K.Judgment.Application.Store.app",
            "VLean.K.Judgment.Application.Store.pi",
            "VLean.K.Judgment.Application.Store.app_fields",
            "VLean.K.Judgment.Application.Store.const_fields",
            "VLean.K.Judgment.Application.Store.lbr",
            "VLean.K.Judgment.Application.Store.singleton",
        ],
        "Proof.K.Judgment.Application": [
            "VLean.K.Judgment.Application.check_app_row",
            "VLean.K.Judgment.Application.check_app_open_row",
            "VLean.K.Judgment.Application.infer_app_row",
        ],
        "Proof.K.Judgment.Rule": [
            "VLean.K.Judgment.Rule.of_provider",
            "VLean.K.Judgment.Rule.Active.expr",
            "VLean.K.Judgment.Rule.Active.col",
            "VLean.K.Judgment.Rule.Active.closed",
            "VLean.K.Judgment.Rule.Active.descent",
        ],
        "Proof.K.Judgment.Reduction": [
            "VLean.K.Judgment.Rule.Active.app",
            "VLean.K.Judgment.Rule.Active.red",
            "VLean.K.Judgment.Rule.red_app",
            "VLean.K.Judgment.Rule.red_trans",
        ],
        "Proof.K.Judgment.Application.Rows": [
            "VLean.K.Judgment.Application.Active.of_row",
            "VLean.K.Judgment.Application.Active.column",
            "VLean.K.Judgment.Application.Active.recordAt",
            "VLean.K.Judgment.Application.Active.requestAt",
            "VLean.K.Judgment.Application.Active.test_one",
            "VLean.K.Judgment.Application.Active.select_one",
            "VLean.K.Judgment.Application.Active.optional_one",
            "VLean.K.Judgment.Application.Active.ranked",
        ],
        "Proof.K.Judgment.Single": [
            "VLean.K.Judgment.Rule.Active.open_single",
            "VLean.K.Judgment.Rule.Active.letExpr",
            "VLean.K.Judgment.Rule.red_beta",
            "VLean.K.Judgment.Rule.red_zeta",
            "VLean.K.Judgment.Rule.infer_let",
        ],
        "Proof.K.Judgment.CheckLet": [
            "VLean.K.Judgment.Rule.Active.optional",
            "VLean.K.Judgment.Rule.Active.check",
            "VLean.K.Judgment.Rule.check_let",
        ],
        "Proof.K.Judgment.Binders": [
            "VLean.K.Judgment.Binders.check_lam_row",
            "VLean.K.Judgment.Binders.check_pi_row",
            "VLean.K.Judgment.Binders.infer_lam_row",
            "VLean.K.Judgment.Binders.infer_pi_row",
        ],
        "Proof.K.Literals": [
            "VLean.K.Literals.commit_toList",
            "VLean.K.Literals.source_unique",
            "VLean.K.Literals.readNat_of_source",
            "VLean.K.Literals.readString_of_source",
            "VLean.K.Literals.literalAuthentication",
            "VLean.K.Literals.natDigit_agrees",
            "VLean.K.Literals.stringScalar_agrees",
        ],
        "Proof.K.Instantiation": [
            "VLean.K.Instantiation.inputs_satisfiable",
            "VLean.K.Instantiation.Arg.meaning",
            "VLean.K.Instantiation.node_descends",
            "VLean.K.Instantiation.skip_out",
            "VLean.K.Instantiation.Node.inst",
            "VLean.K.Instantiation.inst_of_request",
        ],
        "Proof.K.Instantiation.Execution": [
            "VLean.K.Instantiation.inst_of_checked_batch",
            "VLean.K.Instantiation.inst_of_digests",
        ],
        "Proof.EndToEnd.Readback.Levels": [
            "VLean.EndToEnd.Encoder.Logged.pop",
            "VLean.EndToEnd.Encoder.Logged.emit",
            "VLean.EndToEnd.Encoder.Logged.object",
            "VLean.EndToEnd.Encoder.logged_hash",
            "VLean.EndToEnd.Encoder.logged_scalar",
            "VLean.EndToEnd.Encoder.built_option",
            "VLean.EndToEnd.Encoder.built_require",
            "VLean.EndToEnd.Encoder.read_level",
            "VLean.EndToEnd.Encoder.read_levels_aux",
            "VLean.EndToEnd.Encoder.read_levels",
        ],
        "Proof.EndToEnd.Readback.Literals": [
            "VLean.EndToEnd.Encoder.read_nat",
            "VLean.EndToEnd.Encoder.read_string",
        ],
        "Proof.K.Abstraction": [
            "VLean.K.Abstraction.readsAbs",
        ],
        "Proof.K.Abstraction.Scope": [
            "VLean.K.Abstraction.scope_of_request",
        ],
        "Proof.EndToEnd.Readback.Term": [
            "VLean.EndToEnd.Encoder.read_expr",
        ],
        "Proof.EndToEnd.Readback": [
            "VLean.EndToEnd.Encoder.theorem_type",
            "VLean.EndToEnd.Encoder.ClaimExecution.type_of_info",
        ],
        "Proof.K.Judgment.Equality.Binding": [
            "VLean.K.Judgment.Equality.Active.fresh",
            "VLean.K.Judgment.Equality.Active.array",
            "VLean.K.Judgment.Equality.Active.substitute",
            "VLean.K.Judgment.Equality.Active.binding",
            "VLean.K.Judgment.Equality.Active.binderArgs",
            "VLean.K.Judgment.Equality.Active.check",
            "VLean.K.Judgment.Equality.Active.comparison",
            "VLean.K.Judgment.Equality.defeq_of_binder",
        ],
        "Proof.K.Spine": [
            "VLean.K.Spine.readsSpine",
        ],
        "Proof.K.Arrays.Equality": [
            "VLean.K.Arrays.Equality.nilArray",
            "VLean.K.Arrays.Equality.snocArray",
            "VLean.K.Arrays.Equality.eq_of_request",
        ],
        "Proof.K.Judgment.Equality.Constant": [
            "VLean.K.Judgment.Equality.Active.const_read",
            "VLean.K.Judgment.Equality.Active.const_same",
            "VLean.K.Judgment.Equality.defeq_of_const",
        ],
        "Proof.K.Judgment.Constants.DeclarationRanks": [
            "VLean.K.Judgment.Constants.declaration_rank",
        ],
        "Proof.K.Judgment.Constants.Rows": [
            "VLean.K.Judgment.Constants.of_provider",
        ],
        "Proof.K.Judgment.Constants": [
            "VLean.K.Judgment.Constants.Active.declarationDescent",
            "VLean.K.Judgment.Constants.ReadsConstType.mono",
            "VLean.K.Judgment.Constants.check_const_row",
            "VLean.K.Judgment.Constants.infer_const_row",
        ],
        "Proof.K.Slot.Owner": [
            "VLean.K.Slot.owner_of_checked",
            "VLean.K.Slot.owner_of_read",
            "VLean.K.Slot.owner_of_request",
        ],
        "Proof.K.Slot.Sources": [
            "VLean.K.Slot.source_quotient",
            "VLean.K.Slot.slot_address",
        ],
        "Proof.K.Slot.SourceRow": [
            "VLean.K.Slot.source_of_request",
            "VLean.K.Slot.address_of_slot",
            "VLean.K.Slot.SourceRow.address",
            "VLean.K.Slot.SourceRow.opens",
            "VLean.K.Slot.SourceRow.request",
            "VLean.K.Slot.SourceRow.import_valid",
            "VLean.K.Slot.Owner.source",
        ],
        "Proof.K.LevelNorm.Routing": [
            "VLean.K.LevelNorm.provider_of_request",
            "VLean.K.LevelNorm.shape_of_record",
            "VLean.K.LevelNorm.Live.shape",
            "VLean.K.LevelNorm.Live.view",
        ],
        "Proof.K.LevelSubstitution": [
            "VLean.K.LevelSubstitution.readsLInstS",
        ],
        "Proof.K.LevelSubstitution.Arrays": [
            "VLean.K.LevelSubstitution.readsLInstAS",
        ],
        "Proof.K.LevelSubstitution.Levels": [
            "VLean.K.LevelSubstitution.readsLInstLS",
        ],
        "Proof.K.LevelSubstitution.Expressions": [
            "VLean.K.LevelSubstitution.readsLInstS_of_operators",
        ],
        "Proof.K.LevelNorm": [
            "VLean.K.LevelNorm.levelNorms",
        ],
        "Proof.K.LevelNorm.Offset": [
            "VLean.K.LevelNorm.offsetBase_sound",
            "VLean.K.LevelNorm.offsetSucc_sound",
            "VLean.K.LevelNorm.Checked.offsets",
        ],
        "Proof.K.LevelNorm.Descent": [
            "VLean.K.LevelNorm.list_step",
            "VLean.K.LevelNorm.descent",
        ],
        "Proof.K.LevelNorm.Flat": [
            "VLean.K.LevelNorm.flatLeaf_sound",
            "VLean.K.LevelNorm.flatL_sound",
            "VLean.K.LevelNorm.flatR_sound",
            "VLean.K.LevelNorm.Checked.flats",
        ],
        "Proof.K.LevelNorm.Domination": [
            "VLean.K.LevelNorm.domNMax_sound",
            "VLean.K.LevelNorm.domNLeaf_sound",
            "VLean.K.LevelNorm.Checked.dominations",
        ],
        "Proof.K.LevelNorm.Order": [
            "VLean.K.LevelNorm.ltOffset_sound",
            "VLean.K.LevelNorm.kind_bases",
            "VLean.K.LevelNorm.ltZero_sound",
            "VLean.K.LevelNorm.ltMax_sound",
            "VLean.K.LevelNorm.ltIMax_sound",
            "VLean.K.LevelNorm.ltParam_sound",
            "VLean.K.LevelNorm.ltLhs_sound",
            "VLean.K.LevelNorm.ltRhs_sound",
            "VLean.K.LevelNorm.Checked.orders",
        ],
        "Proof.EndToEnd.Soundness": [
            "VLean.EndToEnd.soundness_of_recursion",
            "VLean.EndToEnd.soundness_of_kernel",
            "VLean.EndToEnd.soundness_of_admission",
            "VLean.EndToEnd.MatchedAdmittedClaim.hasModel",
            "VLean.EndToEnd.soundness_of_matched_admission",
        ],
        "Proof.EndToEnd.Prelude": [
            "VLean.EndToEnd.Prelude.buildPublicWithNested",
            "VLean.EndToEnd.Prelude.soundness",
            "VLean.EndToEnd.Prelude.soundnessStandard",
            "VLean.EndToEnd.AdmittedClaim.hasModel",
        ],
        "Proof.EndToEnd.Prelude.Run": [
            "VLean.EndToEnd.Prelude.Run.fold",
            "VLean.EndToEnd.Prelude.stream_run",
            "VLean.EndToEnd.Prelude.stream_accepted",
            "VLean.EndToEnd.Prelude.modeled",
        ],
        "Proof.K.Slot.Type": [
            "VLean.K.Slot.type_of_provider",
            "VLean.K.Slot.TypeRecord.source",
        ],
        "Proof.K.Spans": [
            "VLean.K.Spans.unit_semantics",
            "VLean.K.Spans.staged_bounds",
            "VLean.K.Spans.point_bounds",
            "VLean.K.Spans.intersecting_agree",
        ],
        "Proof.K.Spans.Rows": [
            "VLean.K.Spans.lookup_of_batch",
            "VLean.K.Spans.row_semantics",
            "VLean.K.Spans.trace_order",
        ],
        "Proof.K.Spans.Inventory": [
            "VLean.K.Spans.shape_of_inventory",
            "VLean.K.Spans.route_of_inventory",
        ],
        "Proof.K.LevelMax": [
            "VLean.K.LevelMax.readsLMaxS",
            "VLean.K.LevelMax.readsLIMaxS",
            "VLean.K.LevelMax.readsLIMaxS_withLevels",
        ],
        "Proof.K.LevelMax.IMax": [
            "VLean.K.LevelMax.imax_of_request",
        ],
        "Proof.K.LevelMax.Max": [
            "VLean.K.LevelMax.max_of_request",
        ],
        "Proof.K.LevelMax.Order": [
            "VLean.K.LevelMax.order_of_request",
        ],
        "Proof.K.LevelMax.Offset": [
            "VLean.K.LevelMax.offset_of_request",
        ],
        "Proof.K.LevelMax.Provider": [
            "VLean.K.LevelMax.receive",
            "VLean.K.LevelMax.Live.request",
            "VLean.K.LevelMax.Live.gated",
            "VLean.K.LevelMax.Live.gatedBy",
            "VLean.K.LevelMax.Live.bound",
        ],
        "Proof.K.LevelMax.Records": [
            "VLean.K.LevelMax.record",
            "VLean.K.LevelMax.Live.record",
            "VLean.K.LevelMax.Shape.isZero",
            "VLean.K.LevelMax.Shape.isParam",
            "VLean.K.LevelMax.Shape.isSucc",
            "VLean.K.LevelMax.Shape.isMax",
            "VLean.K.LevelMax.Shape.isIMax",
            "VLean.K.LevelMax.Shape.ne_zero",
            "VLean.K.LevelMax.Shape.not_succ",
            "VLean.K.LevelMax.Shape.not_max",
            "VLean.K.LevelMax.Record.positive_of_flag",
            "VLean.K.LevelMax.Record.not_positive_of_flag",
            "VLean.K.LevelMax.nonzero_of_indicator",
            "VLean.K.LevelMax.indicator_of_zero",
            "VLean.K.LevelMax.eq_of_sub",
            "VLean.K.LevelMax.eq_of_shift",
            "VLean.K.LevelMax.shift_of_eq",
            "VLean.K.LevelMax.ne_of_shift",
            "VLean.K.LevelMax.one_of_two",
            "VLean.K.LevelMax.selection",
            "VLean.K.LevelMax.distinct_of_request",
            "VLean.K.LevelMax.swap_of_left",
            "VLean.K.LevelMax.swap_of_right",
            "VLean.K.LevelMax.active_of_gate",
            "VLean.K.LevelMax.Live.distinct",
            "VLean.K.LevelMax.distinctChildren_of_not_max",
        ],
        "Proof.K.Literals.Bounded": [
            "VLean.K.Literals.Bounded.readNat_size",
            "VLean.K.Literals.Bounded.unit_natBounded",
        ],
        "Proof.K.Literals.Bounded.Layout": [
            "VLean.K.Literals.Bounded.header_check",
            "VLean.K.Literals.Bounded.zero_at",
            "VLean.K.Literals.Bounded.split_at",
            "VLean.K.Literals.Bounded.header_of_request",
        ],
        "Proof.K.Literals.Bounded.Counts": [
            "VLean.K.Literals.Bounded.top_cases",
            "VLean.K.Literals.Bounded.header_word_count",
        ],
        "Proof.K.Literals.Bounded.Arithmetic": [
            "VLean.K.Literals.Bounded.decode_byteCount",
        ],
        "Proof.K.Judgment.Conversion": [
            "VLean.K.Judgment.Conversion.defeq_of_rule",
        ],
        "Proof.K.Judgment.Conversion.Inventory": [
            "VLean.K.Judgment.Conversion.matches_at",
            "VLean.K.Judgment.Conversion.provides",
        ],
        "Proof.K.Judgment.Conversion.Eta": [
            "VLean.K.Judgment.Conversion.defeq_of_eta",
        ],
        "Proof.K.Judgment.Conversion.Premises": [
            "VLean.K.Judgment.Conversion.opened",
            "VLean.K.Judgment.Conversion.readNormal",
            "VLean.K.Judgment.Conversion.readInfer",
            "VLean.K.Judgment.Conversion.readOptionalRed",
            "VLean.K.Judgment.Conversion.readOptionalDefEq",
            "VLean.K.Judgment.Conversion.tagBit",
            "VLean.K.Judgment.Conversion.lambdaTag",
            "VLean.K.Judgment.Conversion.piTag",
        ],
        "Proof.K.Judgment.Conversion.Irrelevance": [
            "VLean.K.Judgment.Conversion.defeq_of_irrel",
        ],
        "Proof.K.Judgment.Conversion.Projection": [
            "VLean.K.Judgment.Conversion.defeq_of_proj",
        ],
        "Proof.K.Slot.Availability": [
            "VLean.K.Slot.Available.bounds",
            "VLean.K.Slot.Available.zero_iff",
            "VLean.K.Slot.TypeRecord.imported",
            "VLean.K.Slot.TypeRecord.local_source",
        ],
        "Proof.K.Slot.ImportType": [
            "VLean.K.Slot.bound_of_provider",
            "VLean.K.Slot.BoundImport.valid_entry",
            "VLean.K.Slot.BoundImport.address",
        ],
        "Proof.K.Slot.Interface": [
            "VLean.K.Slot.TypeOpening.unique",
            "VLean.K.Slot.Interface.Plan.opening",
        ],
        "Proof.K.Slot.Quotient": [
            "VLean.K.Slot.Interface.quotient_type",
            "VLean.K.Slot.Interface.quotient_opening",
        ],
        "Proof.K.Slot.BoundOpening": [
            "VLean.K.Slot.BoundImport.opening",
            "VLean.K.Slot.type_of_import",
        ],
        "Proof.K.Slot.RecChain": [
            "VLean.K.Slot.RecChain.answer_of_request",
            "VLean.K.Slot.RecChain.suffix",
            "VLean.K.Slot.RecChain.recChain",
        ],
        "Proof.K.Judgment.DeclarationTypes": [
            "VLean.K.Judgment.availableTypes_of_local",
            "VLean.K.Judgment.readsConstType_of_local",
            "VLean.K.Judgment.readsConstValue_of_local",
        ],
        "Proof.K.Shape": [
            "VLean.K.Shape.ReadsNatOp.of_records",
            "VLean.K.Shape.Selected.args_length",
            "VLean.K.Shape.shape_of_const",
            "VLean.K.Shape.shape_of_other",
            "VLean.K.Shape.shapeGuards",
        ],
        "Proof.K.Shape.Inventory": [
            "VLean.K.Shape.Member.listed",
            "VLean.K.Shape.interaction_of_inventory",
            "VLean.K.Shape.member_of_inventory",
        ],
        "Proof.K.Shape.Routing": [
            "VLean.K.Shape.served_of_request",
        ],
        "Proof.K.Shape.Rows": [
            "VLean.K.Shape.selected_of_request",
            "VLean.K.Shape.Selected.gated",
            "VLean.K.Shape.Selected.indicator",
            "VLean.K.Shape.Selected.requestAt",
            "VLean.K.Shape.Selected.recordAt",
            "VLean.K.Shape.Selected.spine",
            "VLean.K.Shape.Selected.headRecord",
            "VLean.K.Shape.Selected.argsRecord",
            "VLean.K.Shape.Selected.natOp",
            "VLean.K.Shape.Selected.constChecks",
            "VLean.K.Shape.Selected.otherCheck",
        ],
        "Proof.K.Shape.Witness": [
            "VLean.K.Shape.Witness.constRow_selected",
            "VLean.K.Shape.Witness.otherRow_selected",
            "VLean.K.Shape.Witness.readsNatOp_of_plain",
            "VLean.K.Shape.Witness.constRow_records",
            "VLean.K.Shape.Witness.constRow_natOp",
        ],
        "Proof.K.Judgment.Normal": [
            "VLean.K.Judgment.Normal.rank_bound",
            "VLean.K.Judgment.Normal.step",
            "VLean.K.Judgment.Normal.readsNormal",
        ],
        "Proof.K.Judgment.Normal.Consumer": [
            "VLean.K.Judgment.Normal.readBelow",
        ],
        "Proof.K.Judgment.Normal.StuckRank": [
            "VLean.K.Judgment.Normal.stuckRankBound",
        ],
        "Proof.K.Judgment.LiteralTyping": [
            "VLean.K.Judgment.LiteralTyping.check_string_row",
            "VLean.K.Judgment.LiteralTyping.check_nat_row",
            "VLean.K.Judgment.LiteralTyping.infer_string_row",
            "VLean.K.Judgment.LiteralTyping.infer_nat_row",
            "VLean.K.Judgment.LiteralTyping.check_literal_row",
            "VLean.K.Judgment.LiteralTyping.infer_literal_row",
        ],
        "Proof.K.Judgment.LiteralTyping.Reads": [
            "VLean.K.Judgment.LiteralTyping.ReadsPin.of_reference",
            "VLean.K.Judgment.LiteralTyping.Reads.of_pins",
            "VLean.K.Judgment.LiteralTyping.ReadsSlotType.of_published",
            "VLean.K.Judgment.LiteralTyping.slotRow",
            "VLean.K.Judgment.LiteralTyping.Member.Active.record",
            "VLean.K.Judgment.LiteralTyping.Member.Active.address",
            "VLean.K.Judgment.LiteralTyping.Member.Active.premise",
            "VLean.K.Judgment.LiteralTyping.Member.Active.constType",
            "VLean.K.Judgment.LiteralTyping.Member.Active.natCtorSlot",
            "VLean.K.Judgment.LiteralTyping.Member.Active.stringSlot",
            "VLean.K.Judgment.LiteralTyping.Shape.member",
            "VLean.K.Judgment.LiteralTyping.Shape.literal",
            "VLean.K.Judgment.LiteralTyping.Shape.natLiteral",
            "VLean.K.Judgment.LiteralTyping.Shape.strLiteral",
            "VLean.K.Judgment.LiteralTyping.Shape.result",
            "VLean.K.Judgment.LiteralTyping.of_provider",
        ],
        "Proof.Families.NestedPublicContextFold": [
            "VLean.FamilySoundness.NestedPublicContextFold.admits_typeFields",
            "VLean.FamilySoundness.NestedPublicContextFold.admits_slotType",
        ],
        "Proof.EndToEnd.QueryBound": [
            "VLean.EndToEnd.checkTree_replay",
            "VLean.EndToEnd.errorBound_le_closed",
            "VLean.EndToEnd.errorBound_ge_triangular",
            "VLean.EndToEnd.errorBound_le_linear_of_cap",
            "VLean.EndToEnd.errorBound_linear",
            "VLean.EndToEnd.errorBound_linear_60",
            "VLean.EndToEnd.errorBound_mono",
            "VLean.EndToEnd.errorBound_eq_one",
            "VLean.EndToEnd.errorBound_lt_two_to_neg_128",
            "VLean.EndToEnd.theoremRow_bound_128",
        ],
        "Proof.K.Judgment.Delta": [
            "VLean.K.Judgment.Delta.ReadsConstValue.mono",
            "VLean.K.Judgment.Delta.red_delta_row",
        ],
        "Proof.K.Judgment.Delta.Rows": [
            "VLean.K.Judgment.Delta.declaration_requests",
            "VLean.K.Judgment.Delta.natOp_request",
            "VLean.K.Judgment.Delta.of_provider",
        ],
        "Proof.K.Judgment.Delta.Value": [
            "VLean.K.Judgment.Delta.value_provider",
        ],
        "Proof.K.Judgment.Fact": [
            "VLean.K.Judgment.fact_has_no_type",
            "VLean.K.Judgment.level_not_expression",
            "VLean.K.Judgment.entryMeaning_of_fact",
            "VLean.K.Judgment.backed_of_judgment_export",
        ],
        "Proof.K.Judgment.Stuck": [
            "VLean.K.Judgment.Stuck.step",
        ],
        "Proof.K.Judgment.Stuck.Premises": [
            "VLean.K.Judgment.Stuck.gated_request",
            "VLean.K.Judgment.Stuck.gated_zero",
            "VLean.K.Judgment.Stuck.gated_column",
            "VLean.K.Judgment.Stuck.bit",
            "VLean.K.Judgment.Stuck.closed",
            "VLean.K.Judgment.Stuck.smaller",
            "VLean.K.Judgment.Stuck.stuckBelow",
            "VLean.K.Judgment.Stuck.inferBelow",
            "VLean.K.Judgment.Stuck.optionalRed",
            "VLean.K.Judgment.Stuck.readLevelNil",
            "VLean.K.Judgment.Stuck.readLevelZero",
            "VLean.K.Judgment.Stuck.guard",
        ],
        "Proof.K.Judgment.Stuck.Concat": [
            "VLean.K.Judgment.Stuck.array_nil",
            "VLean.K.Judgment.Stuck.array_snoc",
            "VLean.K.Judgment.Stuck.readsConcat",
        ],
        "Proof.K.Judgment.Stuck.BaseRows": [
            "VLean.K.Judgment.Stuck.fvar_row",
            "VLean.K.Judgment.Stuck.const_row",
            "VLean.K.Judgment.Stuck.proj_row",
            "VLean.K.Judgment.Stuck.quot_row",
            "VLean.K.Judgment.Stuck.succ_row",
        ],
        "Proof.K.Judgment.Stuck.RecursorRows": [
            "VLean.K.Judgment.Stuck.recMany_row",
            "VLean.K.Judgment.Stuck.recOne_row",
            "VLean.K.Judgment.Stuck.recOpaque_row",
        ],
        "Proof.K.Slot.ImportValue": [
            "VLean.K.Slot.value_of_import",
        ],
        "Proof.K.Slot.ImportValue.Opening": [
            "VLean.K.Slot.ValueOpening.typeOpening",
            "VLean.K.Slot.Interface.value_opening",
        ],
        "Proof.K.Nested.Levels.ClNeq": [
            "VLean.K.Nested.Levels.clNeq_of_request",
        ],
        "Proof.K.Nested.Levels.Rows": [
            "VLean.K.Nested.Levels.Live.column",
            "VLean.K.Nested.Levels.Live.need",
            "VLean.K.Nested.Levels.Live.arrayView",
            "VLean.K.Nested.Levels.readLevels_nil",
            "VLean.K.Nested.Levels.readLevels_snoc",
            "VLean.K.Nested.Levels.Live.arrayNil",
            "VLean.K.Nested.Levels.Live.arraySnoc",
        ],
        "Proof.K.Nested.Levels.LConcat": [
            "VLean.K.Nested.Levels.lConcat_of_request",
        ],
        "Proof.K.Nested.Levels.LvNeqA": [
            "VLean.K.Nested.Levels.readLevels_cons",
            "VLean.K.Nested.Levels.npLvNeqA_of_request",
        ],
        "Proof.K.Judgment.Stuck.Fresh": [
            "VLean.K.Judgment.Stuck.fresh_theorem_ranked",
            "VLean.K.Judgment.Stuck.future_recursor_read",
            "VLean.K.Judgment.Stuck.fresh_theorem_read",
        ],
        "Proof.K.Judgment.RedProj": [
            "VLean.K.Judgment.RedProj.red_proj_row",
        ],
        "Proof.K.Point.Export": [
            "VLean.K.Point.fields_of_provider",
            "VLean.K.Point.entryMeaning_of_point",
            "VLean.K.Point.point_facts",
            "VLean.K.Point.entryMeaning_of_admits",
        ],
        "Proof.K.History.Replay": [
            "VLean.K.Replay.binding",
            "VLean.K.Point.Recorded.project",
            "VLean.K.History.Admitted.project",
        ],
        "Proof.K.History.Restrict": [
            "VLean.K.Point.Recorded.restrict",
            "VLean.K.History.Admitted.retains",
        ],
        "Proof.EndToEnd.History": [
            "VLean.EndToEnd.StatementOpening.used",
            "VLean.EndToEnd.Slice.matching",
            "VLean.EndToEnd.published_of_schedule",
            "VLean.EndToEnd.soundness_of_history",
        ],
        "Proof.K.History.Batch": [
            "VLean.K.History.Setup.of_run",
        ],
        "Proof.K.History.Judgments": [
            "VLean.K.History.Batch.below",
            "VLean.K.History.Batch.below_masked",
            "VLean.K.History.Batch.fact",
        ],
        "Proof.K.History.Prefix": [
            "VLean.K.History.Batch.judgments_before",
            "VLean.K.History.Batch.earlier",
            "VLean.K.History.Batch.prepare",
        ],
        "Proof.K.History.Step": [
            "VLean.K.History.Batch.judgment",
            "VLean.K.History.Batch.point",
            "VLean.K.History.batchStep",
        ],
        "Proof.K.History.Schedule": [
            "VLean.K.History.Serves.extend",
            "VLean.K.History.Supplies.extend",
            "VLean.K.History.supplies_of_batch",
            "VLean.K.Schedule.interpret",
        ],
        "Proof.K.Schedule": [
            "VLean.K.Schedule.nodup",
            "VLean.K.Schedule.opened",
            "VLean.K.Schedule.derived",
            "VLean.K.Schedule.through",
            "VLean.K.schedule_of_derived",
            "VLean.K.derived_iff_scheduled",
        ],
        "Proof.K.Nested.Apps": [
            "VLean.K.Nested.Apps.npRepF_of_request",
            "VLean.K.Nested.Apps.npErase_of_request",
            "VLean.K.Nested.Apps.npRepF_conLeche_of_request",
            "VLean.K.Nested.Apps.npErase_conLeche_of_request",
        ],
        "Proof.K.Point.Definition.Rows": [
            "VLean.K.Point.Definition.provider_address",
            "VLean.K.Point.Definition.premises_of_provider",
        ],
        "Proof.K.Point.Definition": [
            "VLean.K.ExportCore.ActiveRow.definition_pointStep",
        ],
        "Proof.K.Point.Axiom.Rows": [
            "VLean.K.Point.Axiom.provider_address",
            "VLean.K.Point.Axiom.premises_of_provider",
        ],
        "Proof.K.Point.Axiom": [
            "VLean.K.Point.Axiom.type_closed",
            "VLean.K.ExportCore.ActiveRow.axiom_pointStep",
        ],
        "Proof.EndToEnd.Readback.Name": [
            "VLean.EndToEnd.Encoder.ReadsName.eq",
            "VLean.EndToEnd.Encoder.read_name",
        ],
        "Proof.EndToEnd.Readback.Address": [
            "VLean.EndToEnd.Encoder.Logged.restrict",
            "VLean.EndToEnd.Encoder.theorem_name",
            "VLean.EndToEnd.Encoder.ClaimExecution.target_name",
            "VLean.EndToEnd.StatementOpening.theorem_name",
        ],
        "Proof.EndToEnd.Readback.Simple": [
            "VLean.EndToEnd.Encoder.simple_name",
        ],
        "Proof.EndToEnd.Readback.Member": [
            "VLean.EndToEnd.Encoder.memberInfo_name",
            "VLean.EndToEnd.Encoder.stamped",
            "VLean.EndToEnd.Encoder.member_item",
            "VLean.EndToEnd.Encoder.mapM_logged",
            "VLean.EndToEnd.Encoder.Item.find",
        ],
        "Proof.EndToEnd.Readback.Block": [
            "VLean.EndToEnd.Encoder.block_names",
        ],
        "Proof.EndToEnd.Readback.Table": [
            "VLean.EndToEnd.Encoder.TableNamed.lookup",
            "VLean.EndToEnd.Encoder.TableNamed.unique",
            "VLean.EndToEnd.Encoder.ClaimExecution.table_named",
            "VLean.EndToEnd.Encoder.addressSlot_injective",
            "VLean.EndToEnd.Encoder.logNames_address",
            "VLean.EndToEnd.Encoder.contextNames_of_log",
        ],
        "Proof.EndToEnd.BlockMembers": [
            "VLean.EndToEnd.Encoder.inspectBlock_members_records_perm",
            "VLean.EndToEnd.Encoder.inspectBlock_members_names_nodup",
        ],
        "Proof.EndToEnd.BlockMembers.Fields": [
            "VLean.EndToEnd.Encoder.BlockMembers.map_former_index",
            "VLean.EndToEnd.Encoder.BlockMembers.map_former_record",
            "VLean.EndToEnd.Encoder.BlockMembers.map_ctor_record",
            "VLean.EndToEnd.Encoder.inspectBlock_members_fields_nodup",
            "VLean.EndToEnd.Encoder.inspectBlock_member_eq_of_fields_eq",
        ],
        "Proof.EndToEnd.Readback.Checked": [
            "VLean.EndToEnd.StatementOpening.readHeader_eq",
        ],
        "Proof.K.Slot.Reserved.Setup": [
            "VLean.K.Slot.Reserved.pins_of_mem_support",
            "VLean.K.Slot.Reserved.pinCalls_of_replay",
        ],
        "Proof.K.Slot.Reserved.Rows": [
            "VLean.K.Slot.Reserved.Valid.address_and_public",
        ],
        "Proof.K.Slot.Reserved": [
            "VLean.K.Slot.Reserved.address_and_public_of_read_of_setup",
            "VLean.K.Slot.Reserved.address_of_request_of_setup",
        ],
        "Proof.K.NatOp.Setup": [
            "VLean.K.NatOp.pins_of_mem_support",
        ],
        "Proof.K.NatOp.Rows": [
            "VLean.K.NatOp.Valid.cls",
            "VLean.K.NatOp.Valid.flag",
        ],
        "Proof.K.NatOp": [
            "VLean.K.NatOp.record_of_request",
            "VLean.K.NatOp.readsNatOp",
            "VLean.K.NatOp.read_row",
            "VLean.K.NatOp.AddressAgrees.agrees",
            "VLean.K.NatOp.readsNatOp_of_addresses",
            "VLean.K.NatOp.AddressAgrees.of_replay",
            "VLean.K.NatOp.readsNatOp_of_setup",
        ],
        "Proof.EndToEnd.Readback.History": [
            "VLean.EndToEnd.SharedNames.published_type",
            "VLean.EndToEnd.SharedNames.target_type",
        ],
        "Proof.K.Point.Published": [
            "VLean.K.Point.Published.publishPoint",
            "VLean.K.Point.Published.publishQuotient",
            "VLean.K.Point.Published.now",
            "VLean.K.Point.published_of_mem",
            "VLean.K.Point.Published.of_same_fields",
        ],
        "Proof.K.Point.Local": [
            "VLean.K.Point.slot_fields",
            "VLean.K.Point.point_type_rank",
        ],
        "Proof.K.Point.Prefix": [
            "VLean.K.Point.InPrefix.localTypes_of_extension",
            "VLean.K.Point.InPrefix.published",
            "VLean.K.Point.InPrefix.localTypes",
            "VLean.K.Point.InPrefix.localValues",
        ],
        "Proof.K.Slot.Staged": [
            "VLean.K.Slot.Staged.slot_of_request",
            "VLean.K.Slot.Available.rank_eq_of_point_kind",
        ],
        "Proof.K.Slot.Staged.Inventory": [
            "VLean.K.Slot.Staged.route_of_inventory",
        ],
        "Proof.K.AxiomSets": [
            "VLean.K.AxiomSets.point_read",
            "VLean.K.AxiomSets.batch_of_checked",
            "VLean.K.AxiomSets.setup_of_prepared",
            "VLean.K.AxiomSets.empty_of_batch",
            "VLean.K.AxiomSets.axiom_singleton_of_batch",
            "VLean.K.AxiomSets.statement_bound",
            "VLean.K.AxiomSets.point_bound_of_batch",
        ],
        "Proof.K.AxiomSets.Opening": [
            "VLean.K.AxiomSets.prefix_of_read",
            "VLean.K.AxiomSets.prefix_opening",
            "VLean.K.AxiomSets.opened_of_read",
            "VLean.K.AxiomSets.empty_of_read",
            "VLean.K.AxiomSets.empty_record",
            "VLean.K.AxiomSets.singleton_of_request",
            "VLean.K.AxiomSets.singleton_record",
        ],
        "Proof.K.Judgment.Projection": [
            "VLean.K.Judgment.Projection.check_proj_row",
            "VLean.K.Judgment.Projection.infer_proj_row",
        ],
        "Proof.K.Judgment.Projection.Cursor": [
            "VLean.K.Judgment.Projection.readsCursor",
        ],
        "Proof.K.Judgment.Projection.Result": [
            "VLean.K.Judgment.Projection.readsProjResult",
        ],
        "Proof.K.Judgment.Projection.Guard": [
            "VLean.K.Judgment.Projection.readsProjectionGuard",
        ],
        "Proof.K.Judgment.Projection.Tail": [
            "VLean.K.Judgment.Projection.readsPiTail",
        ],
        "Proof.K.Judgment.Projection.Prefix": [
            "VLean.K.Judgment.Projection.open_snoc",
            "VLean.K.Judgment.Projection.Opened.start",
            "VLean.K.Judgment.Projection.Opened.step",
            "VLean.K.Judgment.Projection.readsFieldPrefix",
        ],
        "Proof.K.Judgment.Projection.LInst": [
            "VLean.K.Judgment.Projection.readsLInst",
        ],
        "Proof.K.Point.Occurrence": [
            "VLean.K.Point.Occurrence.Represented.weaken",
            "VLean.K.Point.Occurrence.id_mem",
            "VLean.K.Point.Occurrence.agree",
            "VLean.K.Point.Occurrence.Represented.transfer",
            "VLean.K.Point.inPrefix_iff",
        ],
        "Proof.K.Point.Build": [
            "VLean.K.Point.Below.before",
            "VLean.K.Point.point_index",
            "VLean.K.Point.Ready.extend",
            "VLean.K.Point.InPrefix.weaken",
            "VLean.K.Point.build",
        ],
        "Proof.K.Point.Addresses": [
            "VLean.K.Point.address_opening",
        ],
        "Proof.K.Judgment.NatAdd": [
            "VLean.K.Judgment.NatAdd.red_nat_add_row",
        ],
        "Proof.K.Judgment.NatAdd.Chain": [
            "VLean.K.Judgment.NatAdd.addition_of_request",
        ],
        "Proof.K.Judgment.NatAdd.Literal": [
            "VLean.K.Judgment.NatAdd.nat_record",
            "VLean.K.Judgment.NatAdd.literal_of_record",
            "VLean.K.Judgment.NatAdd.digit_of_record",
        ],
        "Proof.K.AxiomSets.Union": [
            "VLean.K.AxiomSets.Union.empty_signed_of_run",
            "VLean.K.AxiomSets.Union.union_of_request",
            "VLean.K.AxiomSets.Union.union_exact_of_request",
        ],
        "Proof.K.AxiomSets.Union.Prefix": [
            "VLean.K.AxiomSets.Union.prefix_reads_agree",
            "VLean.K.AxiomSets.Union.pred_val",
            "VLean.K.AxiomSets.Union.absorb_snoc",
            "VLean.K.AxiomSets.Union.member_of_request",
            "VLean.K.AxiomSets.Union.member_of_opening",
        ],
        "Proof.K.AxiomSets.Union.Subset": [
            "VLean.K.AxiomSets.Union.subset_step",
            "VLean.K.AxiomSets.Union.subset_prefix",
            "VLean.K.AxiomSets.Union.subset_of_request",
            "VLean.K.AxiomSets.Union.empty_member_bound",
            "VLean.K.AxiomSets.Union.subset_below_of_request",
            "VLean.K.AxiomSets.Union.positive_subset_below_of_request",
        ],
        "Proof.K.Slot.PublicNames": [
            "VLean.K.Slot.PublicNames.public_reads_same_id",
            "VLean.K.Slot.PublicNames.point_requests_same_id",
        ],
        "Proof.K.Slot.PublicNames.Occurrence": [
            "VLean.K.Slot.PublicNames.PublicRead.occurs",
            "VLean.K.Slot.PublicNames.point_store_row_public",
            "VLean.K.Slot.PublicNames.point_read_public",
        ],
        "Proof.K.Point.Binding": [
            "VLean.K.Point.Binding.agree",
            "VLean.K.Point.binding_of_row",
        ],
        "Proof.K.Point.History": [
            "VLean.K.Point.PackageMember.origin",
            "VLean.K.Point.Recorded.origin",
            "VLean.K.Point.Binding.point_only",
            "VLean.K.Point.Recorded.empty",
            "VLean.K.Point.Recorded.point",
            "VLean.K.Point.Recorded.newNames",
            "VLean.K.Point.Recorded.reuse",
        ],
        "Proof.K.Point.Extend": [
            "VLean.K.Point.Occurrence.decl_name",
            "VLean.K.Point.Recorded.ready",
            "VLean.K.Point.Recorded.extendPrefix",
        ],
        "Proof.EndToEnd.Published": [
            "VLean.EndToEnd.StatementOpening.published_target",
            "VLean.EndToEnd.StatementOpening.matched_of_published",
        ],
        "Proof.K.Point.Transport": [
            "VLean.K.Point.Reading.point_name",
            "VLean.K.Point.Recorded.publish",
            "VLean.K.Point.exported_fields",
            "VLean.K.Point.Recorded.transport",
        ],
        "Proof.K.Point.QuotientKind": [
            "VLean.K.Point.quotientKinds",
        ],
        "Proof.K.Judgment.StructureEq": [
            "VLean.K.Judgment.StructureEq.defeq_of_rule",
        ],
        "Proof.K.Judgment.StructureEq.Fields": [
            "VLean.K.Judgment.StructureEq.readsEtaFields",
        ],
        "Proof.K.Judgment.StructureEq.Pairs": [
            "VLean.K.Judgment.StructureEq.readsParameterPairs",
        ],
        "Proof.K.Judgment.Quotient": [
            "VLean.K.Judgment.Quotient.red_quotient_row",
        ],
        "Proof.K.Judgment.Quotient.Apps": [
            "VLean.K.Judgment.Quotient.readsApps",
        ],
        "Proof.K.Judgment.Quotient.Rows": [
            "VLean.K.Judgment.Quotient.active_of_provider",
        ],
        "Proof.K.Judgment.Quotient.Premises": [
            "VLean.K.Judgment.Quotient.ReadsPins.of_reference",
            "VLean.K.Judgment.Quotient.optional_request",
            "VLean.K.Judgment.Quotient.gated_smaller",
            "VLean.K.Judgment.Quotient.optional_defeq",
            "VLean.K.Judgment.Quotient.major_reduces",
            "VLean.K.Judgment.Quotient.HeadSite.declaration",
        ],
        "Proof.K.Point.Quotient": [
            "VLean.K.Point.Quotient.ReadsLiftCtor.of_pins",
            "VLean.K.Point.Quotient.selector_route",
            "VLean.K.Point.Quotient.DeclarationRequest.observed",
            "VLean.K.ExportCore.ActiveRow.quotient_step",
        ],
        "Proof.K.Point.Quotient.Rows": [
            "VLean.K.Point.Quotient.route_cases",
            "VLean.K.Point.Quotient.entry_address",
            "VLean.K.Point.Quotient.premises_of_provider",
        ],
        "Proof.K.Point.Quotient.Setup": [
            "VLean.K.Point.Quotient.member_address",
            "VLean.K.Point.Quotient.pinned_types",
        ],
        "Proof.K.Judgment.Iota": [
            "VLean.K.Judgment.Iota.Open.mono",
            "VLean.K.Judgment.Iota.Reads.of_inventory",
            "VLean.K.Judgment.Iota.red_iota_row",
            "VLean.K.Judgment.Iota.red_iota_succ_row",
            "VLean.K.Judgment.Iota.red_iota_k_row",
            "VLean.K.Judgment.Iota.red_rows",
            "VLean.K.Judgment.Iota.red_of_checks",
        ],
        "Proof.K.Judgment.Iota.Certificate": [
            "VLean.K.Judgment.Iota.certificateRank",
            "VLean.K.Judgment.Iota.readsCertificate",
            "VLean.K.Judgment.Iota.readsFiring",
        ],
        "Proof.K.Judgment.Iota.Peel": [
            "VLean.K.Judgment.Iota.readsPeelArgs",
        ],
        "Proof.K.AxiomSets.Points": [
            "VLean.K.AxiomSets.point_requests",
            "VLean.K.AxiomSets.point_dependencies",
            "VLean.K.AxiomSets.axiom_mem",
            "VLean.K.AxiomSets.statement_dependencies",
        ],
        "Proof.EndToEnd.Readback.Unique": [
            "VLean.EndToEnd.absorb_deterministic",
            "VLean.EndToEnd.Encoder.ClaimExecution.digests_eq",
            "VLean.EndToEnd.ContextAddress.unique",
        ],
        "Proof.EndToEnd.Readback.Domain": [
            "VLean.EndToEnd.Encoder.ClaimExecution.table_names_perm",
            "VLean.EndToEnd.Encoder.ClaimExecution.table_names_nodup",
            "VLean.EndToEnd.Encoder.ClaimExecution.table_lookup_iff",
            "VLean.EndToEnd.Encoder.ClaimExecution.table_lookup_ne_target",
            "VLean.EndToEnd.ContextAddress.ne_target",
        ],
        "Proof.EndToEnd.Readback.Names": [
            "VLean.EndToEnd.visible_finite",
            "VLean.EndToEnd.visible_injective",
            "VLean.EndToEnd.renaming_of_visible",
        ],
        "Proof.J0.Functional": [
            "VLean.J0.functional_logOf",
        ],
        "Proof.K.GroupedExport": [
            "VLean.K.GroupedExport.columns_of_grouped",
            "VLean.K.GroupedExport.settled_of_not_nested",
            "VLean.K.GroupedExport.settled_of_functional",
            "VLean.K.GroupedExport.tagged_of_settled",
            "VLean.K.GroupedExport.member_of_settled",
            "VLean.K.GroupedExport.member_of_grouped",
            "VLean.K.GroupedExport.slot_of_grouped",
            "VLean.K.GroupedExport.address_of_grouped",
            "VLean.K.GroupedExport.record_of_grouped",
            "VLean.K.GroupedExport.entryMeaning_of_grouped",
            "VLean.K.GroupedExport.entryMeaning_of_admits",
        ],
        "Proof.K.GroupedExport.Meaning": [
            "VLean.K.GroupedExport.Member.typeOpening",
            "VLean.K.GroupedExport.Member.no_value",
            "VLean.K.GroupedExport.Member.entryMeaning",
            "VLean.K.GroupedExport.family_type",
            "VLean.K.GroupedExport.nested_type",
            "VLean.K.GroupedExport.auxiliary_type",
            "VLean.K.GroupedExport.Declared.fact",
            "VLean.K.GroupedExport.Member.entryMeaning_of_admits",
            "VLean.K.GroupedExport.member_of_closed",
            "VLean.K.GroupedExport.entryMeaning_of_closed",
        ],
        "Proof.K.History.Completed": [
            "VLean.K.History.Batch.Cut.last_lt_of_available",
        ],
        "Proof.K.History.Completed.Point": [
            "VLean.K.History.Completed.point_request",
        ],
        "Proof.K.History.Completed.Staged": [
            "VLean.K.History.Completed.span_of_stage_request",
        ],
        "Proof.K.History.Members": [
            "VLean.K.History.type_at_rank",
            "VLean.K.History.extend_declared",
            "VLean.K.History.Batch.Members.extend",
            "VLean.K.History.Batch.stable_of_members",
            "VLean.K.History.Batch.packages_of_install",
            "VLean.K.History.Batch.serve_grouped",
        ],
        "Proof.K.Point.Quotient.Export": [
            "VLean.K.Point.Quotient.slot_of_provider",
            "VLean.K.Point.Quotient.entryMeaning_of_provider",
        ],
        "Proof.K.History.Packages": [
            "VLean.K.History.Batch.quotient_inductive_slot",
            "VLean.K.History.Batch.serve_quotient",
            "VLean.K.History.Batch.exports_of_install",
        ],
        "Proof.K.History.PrimitiveNames.Environment": [
            "VLean.K.History.eagerReduce_mem_historyEntries",
            "VLean.K.History.natOpClass_mem_historyEntries",
            "VLean.K.History.natOpClass_of_mem_historyEntries",
            "VLean.K.History.natAddClass_of_mem_historyEntries",
        ],
        "Proof.K.History.PrimitiveNames": [
            "VLean.K.History.Admitted.eager_address",
            "VLean.K.History.Batch.eager_of_name",
            "VLean.K.History.Admitted.primitive_address",
            "VLean.K.History.Admitted.primitive_of_names",
            "VLean.K.History.Admitted.addition_of_name",
        ],
        "Proof.K.Nested.Shift": [
            "VLean.K.Nested.Shift.npInst1_of_request",
            "VLean.K.Nested.Shift.npInstL_of_request",
            "VLean.K.Nested.Shift.npInst1_of_checked_batch",
            "VLean.K.Nested.Shift.npInstL_of_checked_batch",
            "VLean.K.Nested.Shift.npInst1_agrees_with_inst",
            "VLean.K.Nested.Shift.npInstL_agrees_with_inst",
        ],
        "Proof.K.Nested.Shift.Leaves": [
            "VLean.K.Nested.Shift.auxiliary_reads_satisfiable",
            "VLean.K.Nested.Shift.oneEq_of_live",
            "VLean.K.Nested.Shift.oneGt_of_live",
            "VLean.K.Nested.Shift.listHigh_of_live",
            "VLean.K.Nested.Shift.listHit_of_live",
            "VLean.K.Nested.Shift.listFvHit_of_live",
        ],
        "Proof.EndToEnd.Readback.Pins.Paths": [
            "VLean.EndToEnd.Pins.read_path",
        ],
        "Proof.EndToEnd.Readback.Pins.Trace": [
            "VLean.EndToEnd.Pins.checked",
        ],
        "Proof.EndToEnd.Readback.Pins": [
            "VLean.EndToEnd.Pins.label_injective",
            "VLean.EndToEnd.Pins.protected_iff",
            "VLean.EndToEnd.Pins.read",
            "VLean.EndToEnd.Pins.distinct",
        ],
        "Proof.K.AxiomSets.Expression": [
            "VLean.K.AxiomSets.Expression.referencesWith_same",
            "VLean.K.AxiomSets.Expression.ReferencesWith.mono",
            "VLean.K.AxiomSets.Expression.ReferencesWith.kept",
            "VLean.K.AxiomSets.Expression.references_of_row",
            "VLean.K.AxiomSets.Expression.references_of_request",
            "VLean.K.AxiomSets.Expression.kept_of_request",
            "VLean.K.AxiomSets.Expression.references_or_owner",
            "VLean.K.AxiomSets.Expression.references_of_owners",
        ],
        "Proof.K.AxiomSets.Expression.Checked": [
            "VLean.K.AxiomSets.Expression.references_of_checked",
            "VLean.K.AxiomSets.Expression.kept_of_checked",
        ],
        "Proof.K.Nested.ArrayOps": [
            "VLean.K.Nested.ArrayOps.npInstL_of_request",
        ],
        "Proof.K.Nested.ArrayOps.Take": [
            "VLean.K.Nested.ArrayOps.takeReads",
        ],
        "Proof.K.Nested.ArrayOps.Reverse": [
            "VLean.K.Nested.ArrayOps.reverseReads",
        ],
        "Proof.K.Judgment.Arithmetic": [
            "VLean.K.Judgment.Arithmetic.red_arithmetic_row",
            "VLean.K.Judgment.Arithmetic.red_arithmetic_masked",
            "VLean.K.Judgment.Arithmetic.red_arithmetic_of_pins",
        ],
        "Proof.K.AxiomSets.Support": [
            "VLean.K.AxiomSets.references_of_kept",
            "VLean.K.AxiomSets.ExprBelow.kept",
            "VLean.K.AxiomSets.statement_support",
        ],
        "Proof.EndToEnd.Readback.Assignment": [
            "VLean.EndToEnd.Pins.assign",
            "VLean.EndToEnd.Pins.Named.at_label",
            "VLean.EndToEnd.Pins.Named.protected",
            "VLean.EndToEnd.Pins.Named.read",
            "VLean.EndToEnd.Pins.Named.fixed",
            "VLean.EndToEnd.Pins.Named.primitive",
        ],
        "Proof.K.History.PublishedPins": [
            "VLean.K.History.Admitted.pins_of_names",
            "VLean.K.History.Admitted.quotPins_of_names",
            "VLean.K.History.Admitted.arithmetic_of_names",
        ],
        "Proof.K.History.PublishedPins.Environment": [
            "VLean.K.History.PublishedPins.slotPins_of_history",
        ],
        "Proof.K.History.PublishedPins.Names": [
            "VLean.K.History.PublishedPins.protectedName",
            "VLean.K.History.PublishedPins.point_name_exclusion",
            "VLean.K.History.PublishedPins.family_name_exclusion",
        ],
        "Proof.K.Nested.Substitution": [
            "VLean.K.Nested.Substitution.npLSubst_conLeche",
            "VLean.K.Nested.Substitution.npLSubstA_conLeche",
            "VLean.K.Nested.Substitution.npLSubst1_conLeche",
            "VLean.K.Nested.Substitution.npLInst_conLeche",
        ],
        "Proof.K.Nested.Substitution.ComparisonArrays": [
            "VLean.K.Nested.Substitution.clEqL_of_request",
        ],
        "Proof.K.Nested.Substitution.ExpressionEquality": [
            "VLean.K.Nested.Substitution.npLvlEq_of_request",
        ],
        "Proof.K.Nested.Substitution.Simplify": [
            "VLean.K.Nested.Substitution.clSimp_of_request",
        ],
        "Proof.K.Judgment.NatWords": [
            "VLean.K.Judgment.NatWords.unit_words",
        ],
        "Proof.K.Judgment.NatWords.DigitAdd": [
            "VLean.K.Judgment.NatWords.literalAt_eq",
            "VLean.K.Judgment.NatWords.unit_digit",
            "VLean.K.Judgment.NatWords.unit_add",
        ],
        "Proof.K.History.Producers": [
            "VLean.K.Schedule.produced",
            "VLean.K.Schedule.producers_of_imports",
        ],
        "Proof.K.Judgment.NatLogic.Logic": [
            "VLean.K.Judgment.NatLogic.readsLogic",
        ],
        "Proof.K.Judgment.NatLogic.Shift": [
            "VLean.K.Judgment.NatLogic.readsShift",
        ],
        "Proof.K.Nested.Leq": [
            "VLean.K.Nested.Leq.clLeq_of_request",
            "VLean.K.Nested.Leq.readsClLeq",
        ],
        "Proof.K.Slot.Kind.Import": [
            "VLean.K.Slot.Kind.import_kind",
        ],
        "Proof.K.Slot.Kind.Address": [
            "VLean.K.Slot.Kind.quotient_tag",
            "VLean.K.Slot.Kind.point_or_fact",
            "VLean.K.Slot.Kind.point_address_tag",
            "VLean.K.Slot.Kind.fact_interface",
            "VLean.K.Slot.Kind.point_interface",
        ],
        "Proof.K.Slot.Kind.Point": [
            "VLean.K.Slot.Kind.owner",
            "VLean.K.Slot.Kind.point_kind",
        ],
        "Proof.K.History.PackageKinds": [
            "VLean.K.History.Batch.constructor_kind",
            "VLean.K.History.Batch.eliminator_kind",
        ],
        "Proof.K.History.PointKinds": [
            "VLean.K.History.Admitted.definition_or_theorem",
            "VLean.K.History.Batch.slotKinds",
        ],
        "Proof.K.Slot.Kind.Grouped.Inventory": [
            "VLean.K.Slot.Kind.grouped_route_kinds",
        ],
        "Proof.K.Slot.Kind.Grouped.Address": [
            "VLean.K.Slot.Kind.grouped_address_opening",
            "VLean.K.Slot.Kind.grouped_address_role",
        ],
        "Proof.K.Slot.Kind.Grouped": [
            "VLean.K.Slot.Kind.grouped_slot_kind",
            "VLean.K.Slot.Kind.grouped_kind",
        ],
        "Proof.K.Nested.Replace": [
            "VLean.K.Nested.Replace.npPhApp_of_checked_batch",
            "VLean.K.Nested.Replace.npRepConst_of_checked_batch",
            "VLean.K.Nested.Replace.npRepApps_of_checked_batch",
        ],
        "Proof.K.Nested.Replace.Applications": [
            "VLean.K.Nested.Replace.npRepApps_of_request",
        ],
        "Proof.K.Nested.Replace.Const": [
            "VLean.K.Nested.Replace.npRepConst_of_request",
        ],
        "Proof.K.Nested.Replace.PhApp": [
            "VLean.K.Nested.Replace.npPhApp_of_request",
        ],
        "Proof.K.Slot.Kind.Package": [
            "VLean.K.Slot.Kind.quotient_kind",
            "VLean.K.Slot.Kind.interface_role",
            "VLean.K.Slot.Kind.grouped_interface",
            "VLean.K.Slot.Kind.produced_interface",
            "VLean.K.Slot.Kind.package_kind",
        ],
        "Proof.K.Slot.Kind.Live": [
            "VLean.K.Slot.SourceRow.unit_slot",
            "VLean.K.Slot.unit_slot_of_read",
        ],
        "Proof.K.Judgment.StringRules": [
            "VLean.K.Judgment.StringRules.Group.red",
            "VLean.K.Judgment.StringRules.Group.defeq",
            "VLean.K.Judgment.StringRules.Group.certificates",
            "VLean.K.Judgment.StringRules.Group.of_rows",
            "VLean.K.Judgment.StringRules.Group.of_masked",
        ],
        "Proof.K.Judgment.StringRules.DefEq": [
            "VLean.K.Judgment.StringRules.defeq_string_row",
        ],
        "Proof.K.Judgment.StringRules.Projection": [
            "VLean.K.Judgment.StringRules.red_proj_string_row",
        ],
        "Proof.K.Judgment.StringRules.Iota": [
            "VLean.K.Judgment.StringRules.red_iota_string_row",
        ],
        "Proof.K.Judgment.StringRules.Literal": [
            "VLean.K.Judgment.StringRules.readsLiterals",
        ],
        "Proof.K.Judgment.StringRules.List": [
            "VLean.K.Judgment.StringRules.list_of_request",
        ],
        "Proof.K.Judgment.StringRules.Expansion": [
            "VLean.K.Judgment.StringRules.expansion_of_request",
        ],
        "Proof.K.Nested.Occur": [
            "VLean.K.Nested.Occur.npBOcc_of_checked_batch",
            "VLean.K.Nested.Occur.npOcc_of_checked_batch",
            "VLean.K.Nested.Occur.npOccAny_of_checked_batch",
            "VLean.K.Nested.Occur.npPiDomsOcc_of_checked_batch",
            "VLean.K.Nested.Occur.npMent_of_checked_batch",
            "VLean.K.Nested.Occur.npPiDomMent_of_checked_batch",
            "VLean.K.Nested.Occur.npDepth_of_checked_batch",
            "VLean.K.Nested.Occur.npWsc_of_checked_batch",
            "VLean.K.Nested.Occur.npWscA_of_checked_batch",
            "VLean.K.Nested.Occur.npLBB_of_checked_batch",
            "VLean.K.Nested.Occur.npNoFv_of_checked_batch",
            "VLean.K.Nested.Occur.npScopeA_of_checked_batch",
            "VLean.K.Nested.Occur.npLvIn_of_checked_batch",
            "VLean.K.Nested.Occur.npLvInA_of_checked_batch",
            "VLean.K.Nested.Occur.npLpIn_of_checked_batch",
            "VLean.K.Nested.Occur.npNeq_of_checked_batch",
            "VLean.K.Nested.Occur.indMemberReads_of_checked_batch",
        ],
        "Proof.K.Nested.Lift": [
            "VLean.K.Nested.Lift.npLift_of_request",
            "VLean.K.Nested.Lift.npInstLift_of_request",
            "VLean.K.Nested.Lift.npRange_of_request",
            "VLean.K.Nested.Lift.npLift_of_checked_batch",
            "VLean.K.Nested.Lift.npInstLift_of_checked_batch",
            "VLean.K.Nested.Lift.npRange_of_checked_batch",
            "VLean.K.Nested.Lift.npRange_agrees_with_abs",
        ],
        "Proof.K.Nested.Membership": [
            "VLean.K.Nested.Replace.memberReads_of_inventory",
            "VLean.K.Nested.numbered_store",
            "VLean.K.Nested.numbered_membership",
        ],
        "Proof.K.Nested.Occur.IndMember": [
            "VLean.K.Nested.Occur.membership_of_tests",
            "VLean.K.Nested.Occur.indMemberReads_of_tests",
            "VLean.K.Nested.Occur.membership_of_inventory",
            "VLean.K.Nested.Occur.indMemberReads_of_inventory",
        ],
        "Proof.K.Nested.Tele": [
            "VLean.K.Nested.Tele.reads_of_checked_batch",
        ],
        "Proof.K.Nested.Tele.Drop": [
            "VLean.K.Nested.Tele.npDropL_of_request",
        ],
        "Proof.K.Nested.Tele.Instantiate": [
            "VLean.K.Nested.Tele.npOpen_of_request",
            "VLean.K.Nested.Tele.npInstPis_of_request",
            "VLean.K.Nested.Tele.npPiDomsWith_of_request",
        ],
        "Proof.K.Nested.Tele.Strip": [
            "VLean.K.Nested.Tele.npStrip_of_request",
            "VLean.K.Nested.Tele.npStripL_of_request",
            "VLean.K.Nested.Tele.npPiAll_of_request",
        ],
        "Proof.K.Nested.Tele.Sequences": [
            "VLean.K.Nested.Tele.npBvarSeq_of_request",
            "VLean.K.Nested.Tele.npFvarSeq_of_request",
            "VLean.K.Nested.Tele.npBvarSeq_structPsAt_of_request",
            "VLean.K.Nested.Tele.npFvarSeq_nestPhs_of_request",
        ],
        "Proof.K.Slot.PointNames": [
            "VLean.K.Slot.PointNames.point_name",
            "VLean.K.Slot.PointNames.point_address_same_id",
        ],
        "Proof.K.Nested.LiteralHash": [
            "VLean.K.Nested.LiteralHash.opens_of_request",
            "VLean.K.Nested.LiteralHash.reads_of_batch",
            "VLean.K.Nested.LiteralHash.reads_of_checked_batch",
        ],
        "Proof.K.Nested.LiteralHash.Canonical": [
            "VLean.K.Nested.LiteralHash.PackedOpening.unique",
            "VLean.K.Nested.LiteralHash.Opens.unique",
            "VLean.K.Nested.LiteralHash.Opens.digest_eq",
        ],
        "Proof.K.Nested.LiteralHash.Padding": [
            "VLean.K.Nested.LiteralHash.packed_terminal",
        ],
        "Proof.K.Judgment.NatProduct": [
            "VLean.K.Judgment.NatProduct.product",
            "VLean.K.Judgment.NatProduct.power",
            "VLean.K.Judgment.NatProduct.recordedDigit",
            "VLean.K.Judgment.NatProduct.product_of_decoders",
            "VLean.K.Judgment.NatProduct.power_of_decoders",
        ],
        "Proof.K.Judgment.NatProduct.Inner": [
            "VLean.K.Judgment.NatProduct.inner_of_request",
        ],
        "Proof.K.Judgment.NatProduct.Prefix": [
            "VLean.K.Judgment.NatProduct.prefix_of_request",
        ],
        "Proof.K.Judgment.NatProduct.Product": [
            "VLean.K.Judgment.NatProduct.product_of_request",
        ],
        "Proof.K.Judgment.NatProduct.Power": [
            "VLean.K.Judgment.NatProduct.powerStep",
            "VLean.K.Judgment.NatProduct.powerStep_decreases",
            "VLean.K.Judgment.NatProduct.power_of_request",
        ],
        "Proof.K.Nested.Close": [
            "VLean.K.Nested.Close.npAbs1_of_checked_batch",
            "VLean.K.Nested.Close.npAbsPre_of_checked_batch",
            "VLean.K.Nested.Close.npDrop_of_checked_batch",
            "VLean.K.Nested.Close.npCloseT_of_checked_batch",
            "VLean.K.Nested.Close.npCloseL_of_checked_batch",
            "VLean.K.Nested.Close.npCloseT_at_zero",
            "VLean.K.Nested.Close.npCloseL_at_zero",
            "VLean.K.Nested.Close.npMap_of_checked_batch",
            "VLean.K.Nested.Close.npMap_indexed_at_zero",
        ],
        "Proof.K.History.PublishedKinds": [
            "VLean.K.History.Batch.published_kind",
        ],
        "Proof.K.Judgment.Grouped": [
            "VLean.K.Judgment.Grouped.red_delta_nat",
            "VLean.K.Judgment.Grouped.red_iota_eta",
            "VLean.K.Judgment.Grouped.red",
            "VLean.K.Judgment.Grouped.defeq",
        ],
        "Proof.K.Judgment.Grouped.Primitive": [
            "VLean.K.Judgment.Grouped.primitive_of_typed",
            "VLean.K.Judgment.Grouped.readsPrimitive",
        ],
        "Proof.K.Judgment.Grouped.IotaEta": [
            "VLean.K.Judgment.Grouped.digestCols_total",
            "VLean.K.Judgment.Grouped.feedForward_total",
            "VLean.K.Judgment.Grouped.smaller_at",
            "VLean.K.Judgment.Grouped.iotaEta_row",
        ],
        "Proof.K.Judgment.Grouped.IotaPremises": [
            "VLean.K.Judgment.Iota.ReadsFiring.mono",
        ],
        "Proof.K.Judgment.Grouped.DeltaNat": [
            "VLean.K.Judgment.Grouped.optional",
            "VLean.K.Judgment.Grouped.deltaNatLeft_row",
            "VLean.K.Judgment.Grouped.deltaNatRight_row",
        ],
        "Proof.K.Judgment.Grouped.EtaMajor": [
            "VLean.K.Judgment.Grouped.readsEtaData",
            "VLean.K.Judgment.Grouped.readsEtaMajor",
        ],
        "Proof.K.Judgment.Grouped.EtaFields": [
            "VLean.K.Judgment.Grouped.readsEtaFields",
        ],
        "Proof.K.Judgment.Grouped.Apps": [
            "VLean.K.Judgment.Grouped.readsApps",
        ],
        "Proof.K.Judgment.Grouped.NatSafe": [
            "VLean.K.Judgment.Grouped.safe_step",
            "VLean.K.Judgment.Grouped.safe_rank",
        ],
        "Proof.K.Judgment.Grouped.RedEv": [
            "VLean.K.Judgment.Grouped.positive_read",
            "VLean.K.Judgment.Grouped.sort_record",
            "VLean.K.Judgment.Grouped.redEv_row",
        ],
        "Proof.K.Judgment.Grouped.AppEv": [
            "VLean.K.Judgment.Grouped.appEv_row",
        ],
        "Proof.K.Judgment.Grouped.DeltaOpen": [
            "VLean.K.Judgment.Grouped.deltaOpen_row",
        ],
        "Proof.K.Judgment.Grouped.Premises": [
            "VLean.K.Judgment.Grouped.class_range",
            "VLean.K.Judgment.Grouped.app_read",
            "VLean.K.Judgment.Grouped.nat_read",
            "VLean.K.Judgment.Grouped.primitive_value",
        ],
        "Proof.K.Privacy": [
            "VLean.K.Privacy.exprPrivacy_of_structural",
            "VLean.K.Privacy.readsPublic",
            "VLean.K.Privacy.publicExpr_structural",
            "VLean.K.Privacy.publicExpr",
        ],
        "Proof.K.Nested.Infer": [
            "VLean.K.Nested.Infer.infer_step",
            "VLean.K.Nested.Infer.lams_step",
            "VLean.K.Nested.Infer.spine_step",
            "VLean.K.Nested.Infer.readsAtHeight",
            "VLean.K.Nested.Infer.npInfer_of_request",
            "VLean.K.Nested.Infer.npInferLams_of_request",
            "VLean.K.Nested.Infer.npSpine_of_request",
            "VLean.K.Nested.Infer.readsInference_of_checked_batch",
        ],
        "Proof.K.Nested.View": [
            "VLean.K.Nested.View.viewAny_of_request",
            "VLean.K.Nested.View.viewType_later",
            "VLean.K.Nested.View.sourceSelection_satisfiable",
        ],
        "Proof.K.Nested.View.DataRanks": [
            "VLean.K.Nested.View.data_rank",
            "VLean.K.Nested.View.SourceData.of_declarations",
        ],
        "Proof.K.Nested.View.Setup": [
            "VLean.K.Nested.View.negativeParam_of_replay",
            "VLean.K.Nested.View.blockInterfaceSeed_of_replay",
            "VLean.K.Nested.View.blockType_of_replay",
            "VLean.K.Nested.View.annotationNegatives_of_replay",
        ],
        "Proof.K.Nested.View.Source": [
            "VLean.K.Nested.View.srcInd_of_live",
            "VLean.K.Nested.View.srcCtor_of_live",
            "VLean.K.Nested.View.viewInd_of_request",
            "VLean.K.Nested.View.viewCtor_of_request",
        ],
        "Proof.K.Nested.View.Stage": [
            "VLean.K.Nested.View.StageHead.inert",
            "VLean.K.Nested.View.stage_of_request",
        ],
        "Proof.K.Nested.View.Annotations": [
            "VLean.K.Nested.View.annRole_of_request",
        ],
        "Proof.K.Nested.View.Block": [
            "VLean.K.Nested.View.view_lookup_later",
            "VLean.K.Nested.View.find_viewRecord",
            "VLean.K.Nested.View.source_names_nodup",
            "VLean.K.Nested.View.find_sourceRecord",
            "VLean.K.Nested.View.StageLayout.of_certificate",
            "VLean.K.Nested.View.sourceRecord_type",
            "VLean.K.Nested.View.blkFormer_of_live",
            "VLean.K.Nested.View.blkCtor_of_live",
            "VLean.K.Nested.View.genRec_of_live",
            "VLean.K.Nested.View.fCtor_of_request",
        ],
        "Proof.K.Nested.View.Collections": [
            "VLean.K.Nested.View.ctorList_of_request",
            "VLean.K.Nested.View.allStep_member_earlier",
            "VLean.K.Nested.View.all_of_request",
        ],
        "Proof.K.Nested.View.Definitions": [
            "VLean.K.Nested.View.srcThm_of_live",
            "VLean.K.Nested.View.srcAlias_of_live",
            "VLean.K.Nested.View.srcDefn_of_live",
            "VLean.K.Nested.View.viewDefn_of_request",
        ],
        "Proof.K.Nested.View.Negative": [
            "VLean.K.Nested.View.viewNot_of_request",
        ],
        "Proof.K.Nested.View.Literal": [
            "VLean.K.Nested.View.lit_of_request",
        ],
        "Proof.K.Nested.View.Selection": [
            "VLean.K.Nested.View.sourceInd_lookup",
            "VLean.K.Nested.View.sourceCtor_lookup",
            "VLean.K.Nested.View.sourceDefn_lookup",
            "VLean.K.Nested.View.stageHead_rawInert",
        ],
        "Proof.K.History.Public": [
            "VLean.K.History.public_history",
            "VLean.K.History.Admitted.publicSlots",
            "VLean.K.History.Admitted.exprPrivacy",
        ],
        "Proof.K.History.Arity": [
            "VLean.K.History.arity_of_admits",
        ],
        "Proof.K.History.Tables": [
            "VLean.K.History.Batch.store",
            "VLean.K.History.Batch.importedHere",
            "VLean.K.History.Batch.member_universes",
            "VLean.K.History.Batch.Reads.classes",
            "VLean.K.History.Batch.Reads.constructor_kind",
            "VLean.K.History.Batch.Reads.slotKinds",
            "VLean.K.History.Batch.declarations",
            "VLean.K.History.Batch.recursors",
        ],
        "Proof.K.RecItem.Digest": [
            "VLean.K.RecItem.logged_output",
            "VLean.K.RecItem.opens_of_requests",
            "VLean.K.RecItem.Opens.unique",
        ],
        "Proof.K.RecItem.Import": [
            "VLean.K.RecItem.receive_local",
            "VLean.K.RecItem.sent_of_row",
            "VLean.K.RecItem.chainLink",
            "VLean.K.RecItem.chainRow",
            "VLean.K.RecItem.imported_of_link",
        ],
        "Proof.K.RecItem.Local": [
            "VLean.K.RecItem.setup_zero",
            "VLean.K.RecItem.setup_one",
            "VLean.K.RecItem.LocalPlan.opens",
            "VLean.K.RecItem.LocalPlan.reads",
            "VLean.K.RecItem.LocalPlan.recursor_slot",
            "VLean.K.RecItem.LocalPlan.chain_owner",
            "VLean.K.RecItem.LocalPlan.chain_position",
        ],
        "Proof.K.RecItem": [
            "VLean.K.RecItem.source_of_request",
            "VLean.K.RecItem.LocalRow.binds_operands",
            "VLean.K.RecItem.readsRecItem",
        ],
        "Proof.K.Nested.Compare.LevelNames": [
            "VLean.K.Nested.Compare.level_inj",
            "VLean.K.Nested.Compare.isEquiv_level",
            "VLean.K.Nested.Compare.clEq_true",
            "VLean.K.Nested.Compare.bundleNames_injective",
        ],
        "Proof.K.Nested.Compare.Scalar": [
            "VLean.K.Nested.Compare.npLS_of_request",
            "VLean.K.Nested.Compare.npScalar_of_request",
        ],
        "Proof.K.Nested.Compare.Derivation": [
            "VLean.K.Nested.Compare.npCmp_npTele_of_request",
            "VLean.K.Nested.Compare.npCmp_of_request",
            "VLean.K.Nested.Compare.npTele_of_request",
            "VLean.K.Nested.Compare.npCmpAt_of_request",
        ],
        "Proof.K.Nested.Compare.Stream": [
            "VLean.K.Nested.Compare.InferBelow.mono",
            "VLean.K.Nested.Compare.npLamTele_of_request",
            "VLean.K.Nested.Compare.npStream_of_request",
        ],
        "Proof.K.Nested.Compare": [
            "VLean.K.Nested.Compare.helperChecks_of_test",
            "VLean.K.Nested.Compare.comparisons_of_setting",
            "VLean.K.Nested.Compare.comparisons_of_checked_batch",
        ],
        "Proof.K.Nested.Tables.Bodies": [
            "VLean.K.Nested.Tables.range_drop",
            "VLean.K.Nested.Tables.npProjBodies_of_request",
            "VLean.K.Nested.Tables.npProjBody_of_request",
            "VLean.K.Nested.Tables.npProj_of_request",
            "VLean.K.Nested.Tables.npProjAll_of_request",
        ],
        "Proof.K.Nested.Tables.External": [
            "VLean.K.Nested.Tables.resolveReads",
            "VLean.K.Nested.Tables.tableReads_of_unique",
        ],
        "Proof.K.Nested.Tables.Resolve": [
            "VLean.K.Nested.Tables.npRes_of_request",
        ],
        "Proof.K.Nested.Tables.Walk": [
            "VLean.K.Nested.Tables.shape_members",
            "VLean.K.Nested.Tables.shape_lps",
            "VLean.K.Nested.Tables.members_drop",
            "VLean.K.Nested.Tables.tables_drop",
            "VLean.K.Nested.Tables.tablesStruct_of_live",
            "VLean.K.Nested.Tables.npTables_of_request",
            "VLean.K.Nested.Tables.npTablesDone_of_request",
        ],
        "Proof.K.Nested.Tables.Reads": [
            "VLean.K.Nested.Tables.bundle_names",
            "VLean.K.Nested.Tables.paramNames_block",
        ],
        "Proof.K.Nested.Tables": [
            "VLean.K.Nested.Tables.reads_of_store",
            "VLean.K.Nested.Tables.reads_of_checked_batch",
            "VLean.K.Nested.Tables.certificateTables_of_checked_batch",
            "VLean.K.Nested.Tables.lookups_satisfiable",
        ],
        "Proof.K.Slot.ImportArity": [
            "VLean.K.Slot.SourceRow.import_arity",
            "VLean.K.Slot.SourceRow.import_opening",
        ],
        "Proof.K.History.SourceView": [
            "VLean.K.History.Batch.published_natOp",
            "VLean.K.History.Batch.sourceObservations",
        ],
        "Proof.K.Nested.Typing.Bundle": [
            "VLean.K.Nested.Typing.inference_names",
            "VLean.K.Nested.Typing.comparison_names",
            "VLean.K.Nested.Typing.psCode_eq",
            "VLean.K.Nested.Typing.stageCode_eq",
            "VLean.K.Nested.Typing.stageCode_low",
            "VLean.K.Nested.Typing.stageCode_high",
            "VLean.K.Nested.Typing.bundleAt_codes",
            "VLean.K.Nested.Typing.bundleAt_stage",
            "VLean.K.Nested.Typing.bundleAt_formals",
            "VLean.K.Nested.Typing.bundleAt_view",
        ],
        "Proof.K.Nested.Typing.Source": [
            "VLean.K.Nested.Typing.fresh_views",
            "VLean.K.Nested.Typing.DefinitionSlots.ordinary",
            "VLean.K.Nested.Typing.viewAny_of_history",
            "VLean.K.Nested.Typing.viewDefn_of_history",
        ],
        "Proof.K.Nested.Typing.Leaves": [
            "VLean.K.Nested.Typing.lookup_at",
            "VLean.K.Nested.Typing.viewAny_at",
            "VLean.K.Nested.Typing.viewDefn_at",
            "VLean.K.Nested.Typing.natSlot_at",
            "VLean.K.Nested.Typing.stringSlot_at",
        ],
        "Proof.K.Nested.Typing.Scope": [
            "VLean.K.Nested.Typing.bounded_of_defined",
            "VLean.K.Nested.Typing.formals_nodup",
            "VLean.K.Nested.Typing.formals_named",
            "VLean.K.Nested.Typing.formals_length",
            "VLean.K.Nested.Typing.recursorFormals_nodup",
            "VLean.K.Nested.Typing.recursorFormals_named",
            "VLean.K.Nested.Typing.sourceEntry_declared",
            "VLean.K.Nested.Typing.view_declared",
            "VLean.K.Nested.Typing.view_names_nodup",
            "VLean.K.Nested.Typing.BlockScope.of_certificate",
            "VLean.K.Nested.Typing.GeneratedScope.of_certificate",
        ],
        "Proof.K.Nested.Typing.Encoding": [
            "VLean.K.Nested.Typing.term_rename",
            "VLean.K.Nested.Typing.term_recursorFormals",
            "VLean.K.Nested.Typing.term_shifted",
        ],
        "Proof.K.Nested.Typing.Judgments": [
            "VLean.K.Nested.Typing.checks_of_test",
            "VLean.K.Nested.Typing.withLevels_eq",
            "VLean.K.Nested.Typing.comparison_reads",
            "VLean.K.Nested.Typing.inference_reads",
            "VLean.K.Nested.Typing.inference_at",
            "VLean.K.Nested.Typing.inferBelow",
            "VLean.K.Nested.Typing.typed_of_reads",
            "VLean.K.Nested.Typing.leafReads_of_view",
            "VLean.K.Nested.Typing.typed_of_view",
        ],
        "Proof.K.Nested.Typing": [
            "VLean.K.Nested.Typing.setting_of_batch",
            "VLean.K.Nested.Typing.viewFacts_of_batch",
            "VLean.K.Nested.Typing.typed_stages",
            "VLean.K.Nested.Typing.typed_rules",
            "VLean.K.Nested.Typing.Typed.infer_encoded",
            "VLean.K.Nested.Typing.Typed.infer_shifted",
        ],
        "Proof.K.Nested.Apart.LevelNames": [
            "VLean.K.Nested.Apart.Renamed.eq_iff",
            "VLean.K.Nested.Apart.Renamed.combining",
            "VLean.K.Nested.Apart.Renamed.simplify",
            "VLean.K.Nested.Apart.Renamed.subst",
            "VLean.K.Nested.Apart.leqCore_renamed",
            "VLean.K.Nested.Apart.isEquiv_renamed",
            "VLean.K.Nested.Apart.byIndex_matching",
            "VLean.K.Nested.Apart.renamed_level",
            "VLean.K.Nested.Apart.isEquiv_names",
            "VLean.K.Nested.Apart.isEquivList_names",
            "VLean.K.Nested.Apart.bundle_levels_injective",
        ],
        "Proof.K.Nested.Apart.Leaves": [
            "VLean.K.Nested.Apart.fvar_at",
            "VLean.K.Nested.Apart.const_at",
            "VLean.K.Nested.Apart.app_at",
            "VLean.K.Nested.Apart.differ",
            "VLean.K.Nested.Apart.npDirect_of_request",
            "VLean.K.Nested.Apart.npApartInert_of_request",
        ],
        "Proof.K.Nested.Apart.Pairs": [
            "VLean.K.Nested.Apart.npHeadData_of_request",
            "VLean.K.Nested.Apart.npApartPair_of_request",
            "VLean.K.Nested.Apart.npApartHeads_of_request",
        ],
        "Proof.K.Nested.Apart.Params": [
            "VLean.K.Nested.Apart.npParamApart_of_request",
            "VLean.K.Nested.Apart.npParamsApart_of_request",
            "VLean.K.Nested.Apart.npKeyApart_of_request",
        ],
        "Proof.K.Nested.Apart.Premises": [
            "VLean.K.Nested.Apart.bundle_constants",
            "VLean.K.Nested.Apart.neq_of_request",
            "VLean.K.Nested.Apart.simpReads",
            "VLean.K.Nested.Apart.leqReads",
            "VLean.K.Nested.Apart.equiv_of_request",
            "VLean.K.Nested.Apart.equivList_of_request",
            "VLean.K.Nested.Apart.code_eq_one",
            "VLean.K.Nested.Apart.canon_of_request",
            "VLean.K.Nested.Apart.absM_of_request",
            "VLean.K.Nested.Apart.spine_of_request",
            "VLean.K.Nested.Apart.array_length",
            "VLean.K.Nested.Apart.bounds_at",
            "VLean.K.Nested.Apart.lt_at",
        ],
        "Proof.K.Nested.Apart.Spines": [
            "VLean.K.Nested.Apart.readsAtHeight",
            "VLean.K.Nested.Apart.npApart_of_request",
            "VLean.K.Nested.Apart.npApartArgs_of_request",
        ],
        "Proof.K.Nested.Apart.Witness": [
            "VLean.K.Nested.Apart.reads_satisfiable",
        ],
        "Proof.K.Nested.Apart": [
            "VLean.K.Nested.Apart.meaning_of_inventory",
            "VLean.K.Nested.Apart.stage_of_view",
            "VLean.K.Nested.Apart.meaning_of_checked_batch",
        ],
        "Proof.K.History.Available": [
            "VLean.K.History.Batch.slot_published",
            "VLean.K.History.Batch.slot_at_end",
            "VLean.K.History.Batch.typed_at_end",
            "VLean.K.History.Batch.reads_at_end",
        ],
        "Proof.K.History.Addresses": [
            "VLean.K.History.Assignment.address_slot",
            "VLean.K.History.Batch.slot_tag",
            "VLean.K.History.Batch.code_of_slot",
            "VLean.K.History.Batch.code_at_index",
            "VLean.K.History.Batch.class_at_index",
        ],
        "Proof.K.History.Locality": [
            "VLean.K.History.Locality.Agreement.row",
            "VLean.K.History.Locality.replayChecked",
            "VLean.K.History.Locality.closedSlice",
            "VLean.K.History.Locality.Agreement.ofSlice",
            "VLean.K.History.Locality.replayPins",
            "VLean.K.History.Locality.Agreement.slice",
        ],
        "Proof.K.History.Locality.Witness": [
            "VLean.K.History.Locality.Agreement.splice",
            "VLean.K.History.Locality.changedSlot",
        ],
        "Proof.K.Nested.Header": [
            "VLean.K.Nested.Header.tables_of_read",
            "VLean.K.Nested.Header.blockTables_of_read",
        ],
        "Proof.K.History.Locality.Point": [
            "VLean.K.History.Locality.pointStep",
            "VLean.K.History.Locality.pointStep_of_kept",
        ],
        "Proof.K.History.Temporary": [
            "VLean.K.History.temporary.forward",
            "VLean.K.History.temporary.backward",
            "VLean.K.History.temporary.closed",
            "VLean.K.History.temporary.pointStep",
        ],
        "Proof.K.History.Closure": [
            "VLean.K.History.Closure.publishKept",
            "VLean.K.History.Closure.pointKept",
            "VLean.K.History.Closure.quotientKept",
            "VLean.K.History.Closure.ordinaryKept",
            "VLean.K.History.Closure.nestedKept",
            "VLean.K.History.Closure.termsKept",
            "VLean.K.History.closed_of_admits",
        ],
        "Proof.K.History.Retained": [
            "VLean.K.History.kept_expr",
        ],
        "Proof.K.History.Observations": [
            "VLean.K.History.declaration_agrees",
            "VLean.K.History.judgment_agrees",
            "VLean.K.History.fact_agrees",
        ],
        "Proof.K.History.Before": [
            "VLean.K.History.Batch.reads_before",
        ],
        "Proof.K.Nested.Recursor": [
            "VLean.K.Nested.Recursor.reads_of_setting",
            "VLean.K.Nested.Recursor.resolveReads_of_view",
            "VLean.K.Nested.Recursor.reads_of_batch",
            "VLean.K.Nested.Recursor.recursorClauses_of_batch",
        ],
        "Proof.K.Nested.Recursor.Clauses": [
            "VLean.K.Nested.Recursor.RecursorClauses.of_certificate",
            "VLean.K.Nested.Recursor.recursorClauses_of_request",
            "VLean.K.Nested.Recursor.ruleKeys_of_shapes",
        ],
        "Proof.K.Nested.Recursor.Witness": [
            "VLean.K.Nested.Recursor.premises_satisfiable",
        ],
        "Proof.K.Nested.Select": [
            "VLean.K.Nested.Select.meaning_of_inventory",
            "VLean.K.Nested.Select.meaning_of_checked_batch",
            "VLean.K.Nested.Select.Meaning.relaxedRows",
        ],
        "Proof.K.Nested.Select.Witness": [
            "VLean.K.Nested.Select.premises_satisfiable",
        ],
        "Proof.K.Nested.Normal": [
            "VLean.K.Nested.Normal.external_of_store",
            "VLean.K.Nested.Normal.bit_one",
            "VLean.K.Nested.Normal.Reads.bundle",
            "VLean.K.Nested.Normal.Reads.endsSort_one",
            "VLean.K.Nested.Normal.reads_of_store",
            "VLean.K.Nested.Normal.reads_of_checked_batch",
        ],
        "Proof.K.Nested.ConstructorNames": [
            "VLean.K.Nested.major_ctor_names",
            "VLean.K.Nested.ClassLiterals.of_tables",
            "VLean.K.Nested.ClassLiterals.distinct",
        ],
        "Proof.K.Nested.Classes": [
            "VLean.K.Nested.Classes.results_of_store",
            "VLean.K.Nested.Classes.results_of_checked_batch",
            "VLean.K.Nested.Classes.certificateClasses_of_checked_batch",
        ],
        "Proof.K.Nested.Recursor.Identity": [
            "VLean.K.Nested.Recursor.constructorIds_of_request",
        ],
        "Proof.K.Nested.Select.Certificate": [
            "VLean.K.Nested.Select.names_of_generation",
            "VLean.K.Nested.Select.names_of_certificate",
            "VLean.K.Nested.Select.generator_of_classes",
            "VLean.K.Nested.Select.generator_of_certificate",
        ],
        "Proof.K.Nested.Typing.Normalized": [
            "VLean.K.Nested.Typing.BlockScope.layout",
            "VLean.K.Nested.Typing.normal_headers",
            "VLean.K.Nested.Typing.normal_stages",
            "VLean.K.Nested.Typing.normal_views",
            "VLean.K.Nested.Typing.Normalized.bundle",
            "VLean.K.Nested.Typing.normalized_of_batch",
            "VLean.K.Nested.Typing.typed_of_normalized",
            "VLean.K.Nested.Typing.infer_of_normalized",
        ],
        "Proof.K.Nested.Iota": [
            "VLean.K.Nested.Iota.helperChecks_of_test",
            "VLean.K.Nested.Iota.reads_of_setting",
            "VLean.K.Nested.Iota.reads_of_checked_batch",
            "VLean.K.Nested.Iota.certificateIota_of_checked_batch",
            "VLean.K.Nested.Iota.blockReads_satisfiable",
        ],
        "Proof.K.History.SlotTests": [
            "VLean.K.History.Batch.address_length",
            "VLean.K.History.Batch.slot_of_address",
            "VLean.K.History.Batch.slot_eq_of_address",
            "VLean.K.History.Batch.tested_slot",
            "VLean.K.History.Batch.slotTests",
        ],
        "Proof.K.Nested.Generator": [
            "VLean.K.Nested.Generator.interprets_of_setting",
            "VLean.K.Nested.Generator.setting_of_store",
            "VLean.K.Nested.Generator.store_of_checked_batch",
            "VLean.K.Nested.Generator.interprets_of_checked_batch",
            "VLean.K.Nested.Generator.interprets_of_header",
        ],
        "Proof.K.Nested.Generator.Gen": [
            "VLean.K.Nested.Generator.major_member",
            "VLean.K.Nested.Generator.major_outside",
            "VLean.K.Nested.Generator.npFieldsOf_of_request",
            "VLean.K.Nested.Generator.npCtorGen_of_request",
            "VLean.K.Nested.Generator.npCtorGenAll_of_request",
            "VLean.K.Nested.Generator.npGenStep_of_request",
            "VLean.K.Nested.Generator.gen_of_parts",
            "VLean.K.Nested.Generator.generated_and_visited",
            "VLean.K.Nested.Generator.ctor_requests",
            "VLean.K.Nested.Generator.npGen_of_request",
        ],
        "Proof.K.Nested.Generator.Witness": [
            "VLean.K.Nested.Generator.reads_satisfiable",
        ],
        "Proof.K.Slot.QuotientNames": [
            "VLean.K.Slot.QuotientNames.name_of_request",
            "VLean.K.Slot.QuotientNames.public_of_pin",
            "VLean.K.Slot.QuotientNames.same_id",
        ],
        "Proof.K.History.NestedReader": [
            "VLean.K.History.Batch.default_slot",
            "VLean.K.History.Batch.local_injective",
            "VLean.K.History.Batch.default_expr",
            "VLean.K.History.Batch.default_array",
        ],
        "Proof.K.Nested.HeaderRest": [
            "VLean.K.Nested.HeaderRest.tables_of_read",
            "VLean.K.Nested.HeaderRest.entries_of_read",
        ],
        "Proof.K.Nested.HeaderRest.Consumers": [
            "VLean.K.Nested.HeaderRest.entriesUnique",
            "VLean.K.Nested.HeaderRest.witness_represents",
            "VLean.K.Nested.HeaderRest.memberCode_memberOf",
            "VLean.K.Nested.HeaderRest.Represents.class_read",
            "VLean.K.Nested.HeaderRest.Represents.classCtor_read",
            "VLean.K.Nested.HeaderRest.Represents.genCtor_read",
            "VLean.K.Nested.HeaderRest.Represents.kind_read",
            "VLean.K.Nested.HeaderRest.Represents.slot_read",
            "VLean.K.Nested.HeaderRest.Represents.ih_read",
            "VLean.K.Nested.HeaderRest.tableReads",
            "VLean.K.Nested.HeaderRest.levelNames_injective",
            "VLean.K.Nested.HeaderRest.entryReads",
        ],
        "Proof.K.Nested.HeaderRest.Selection": [
            "VLean.K.Nested.HeaderRest.selectRows",
            "VLean.K.Nested.HeaderRest.outsideCls",
            "VLean.K.Nested.HeaderRest.outsideArrays",
        ],
        "Proof.K.Nested.Formation.Classes": [
            "VLean.K.Nested.Formation.major_of_literal",
            "VLean.K.Nested.Formation.majors",
            "VLean.K.Nested.Formation.classResults",
        ],
        "Proof.K.Nested.SealMembers": [
            "VLean.K.Nested.SealMembers.reads_of_setting",
            "VLean.K.Nested.SealMembers.reads_of_batch",
            "VLean.K.Nested.SealMembers.memberClauses_of_batch",
            "VLean.K.Nested.SealMembers.memberClauses_of_header",
        ],
        "Proof.K.Nested.SealMembers.Clauses": [
            "VLean.K.Nested.SealMembers.MemberClauses.of_certificate",
            "VLean.K.Nested.SealMembers.MemberClauses.parameters",
            "VLean.K.Nested.SealMembers.memberClauses_of_requests",
        ],
        "Proof.K.Nested.SealMembers.Witness": [
            "VLean.K.Nested.SealMembers.premises_satisfiable",
        ],
        "Proof.K.Nested.Gates": [
            "VLean.K.Nested.Gates.Clauses.of_certificate",
            "VLean.K.Nested.Gates.clauses_of_released",
            "VLean.K.Nested.Gates.certified_of_checked_batch",
        ],
        "Proof.K.Nested.Gates.Requests": [
            "VLean.K.Nested.Gates.groups_of_certified",
            "VLean.K.Nested.Gates.requests_of_group",
            "VLean.K.Nested.Gates.released_of_certified",
            "VLean.K.Nested.Gates.gates_of_certified",
        ],
        "Proof.K.Nested.Gates.Witness": [
            "VLean.K.Nested.Gates.meanings_satisfiable",
        ],
        "Proof.K.Nested.Formation.Generation": [
            "VLean.K.Nested.Formation.elimination",
            "VLean.K.Nested.Formation.columns_of_header",
            "VLean.K.Nested.Formation.Columns.agree",
            "VLean.K.Nested.Formation.Columns.generated",
            "VLean.K.Nested.Formation.Columns.generatorReads",
        ],
        "Proof.K.Nested.RootWalk": [
            "VLean.K.Nested.RootWalk.meaning_of_inventory",
            "VLean.K.Nested.RootWalk.meaning_of_checked_batch",
            "VLean.K.Nested.RootWalk.Meaning.root_certificate",
            "VLean.K.Nested.RootWalk.Meaning.seed_certificates",
        ],
        "Proof.K.Nested.RootWalk.Fields": [
            "VLean.K.Nested.RootWalk.leq_names",
            "VLean.K.Nested.RootWalk.leq_of_request",
            "VLean.K.Nested.RootWalk.code_eq_two",
            "VLean.K.Nested.RootWalk.bit_injective",
            "VLean.K.Nested.RootWalk.npFields_of_request",
            "VLean.K.Nested.RootWalk.npAbsCtor_of_request",
        ],
        "Proof.K.Nested.RootWalk.Witness": [
            "VLean.K.Nested.RootWalk.premises_satisfiable",
        ],
        "Proof.K.Nested.RootWalk.View": [
            "VLean.K.Nested.RootWalk.source_entry",
            "VLean.K.Nested.RootWalk.views_of_family",
        ],
        "Proof.K.Nested.Formation.GeneratorTables": [
            "VLean.K.Nested.Formation.GeneratorTables.classReads",
            "VLean.K.Nested.Formation.generatorTables",
            "VLean.K.Nested.Formation.generatorTables_of_read",
        ],
        "Proof.K.Nested.Formation.Members": [
            "VLean.K.Nested.Formation.closed_of_certified",
            "VLean.K.Nested.Formation.flagReads",
            "VLean.K.Nested.Formation.fieldReads",
            "VLean.K.Nested.Formation.memberReads",
            "VLean.K.Nested.Formation.witnessReads",
        ],
        "Proof.K.Family.Empty": [
            "VLean.K.Family.Empty.Checks.of_layout",
            "VLean.K.Family.Empty.ReadsFormation.of_below",
            "VLean.K.ExportCore.ActiveRow.empty_member",
            "VLean.K.ExportCore.ActiveRow.empty_step",
            "VLean.K.ExportCore.ActiveRow.empty_step_named",
            "VLean.K.Family.Empty.published_records",
        ],
        "Proof.K.Family.Empty.History": [
            "VLean.K.History.Admitted.family_newNames",
            "VLean.K.History.Admitted.family_recorded",
            "VLean.K.History.Batch.empty_admitted",
            "VLean.K.History.Batch.empty_declared",
        ],
        "Proof.K.History.GeneratorTests": [
            "VLean.K.History.Batch.scanned_slot",
            "VLean.K.History.Batch.slotEquality",
            "VLean.K.History.Batch.scanTests",
        ],
        "Proof.K.Nested.Formation.GeneratorReads": [
            "VLean.K.Nested.Formation.classes_of_request",
            "VLean.K.Nested.Formation.motive_positions",
            "VLean.K.Nested.Formation.generatorClassReads",
        ],
        "Proof.K.Nested.Formation.Block": [
            "VLean.K.Nested.Formation.memberBounds",
            "VLean.K.Nested.Formation.matches_of_header",
        ],
        "Proof.K.Nested.Formation.ClassTables": [
            "VLean.K.Nested.Formation.ClassTables.reads_of_row",
            "VLean.K.Nested.Formation.ClassTables.reads_of_read",
            "VLean.K.Nested.Formation.ClassTables.recorded_of_request",
            "VLean.K.Nested.Formation.ClassTables.classData_of_request",
        ],
        "Proof.K.Nested.Formation.ClassTables.Reads": [
            "VLean.K.Nested.Formation.ClassTables.slot_closed",
            "VLean.K.Nested.Formation.ClassTables.recursor_bound",
            "VLean.K.Nested.Formation.ClassTables.blockArray",
            "VLean.K.Nested.Formation.ClassTables.headerReads",
        ],
        "Proof.K.Nested.Formation.ClassTables.Recorded": [
            "VLean.K.Nested.Formation.ClassTables.constructorDecl_declares",
            "VLean.K.Nested.Formation.ClassTables.ctors_decl",
            "VLean.K.Nested.Formation.ClassTables.recorded",
        ],
        "Proof.K.Nested.Walk": [
            "VLean.K.Nested.Walk.walkAtHeight",
            "VLean.K.Nested.Walk.meaning_of_inventory",
            "VLean.K.Nested.Walk.meaning_of_checked_batch",
            "VLean.K.Nested.Walk.Meaning.ctors_root",
            "VLean.K.Nested.Walk.Meaning.tele_root",
            "VLean.K.Nested.Walk.Meaning.frame_root",
        ],
        "Proof.K.Nested.Walk.Fields": [
            "VLean.K.Nested.Walk.Outside.head",
            "VLean.K.Nested.Walk.kind_nested",
            "VLean.K.Nested.Walk.stack_flat",
            "VLean.K.Nested.Walk.stack_keep",
            "VLean.K.Nested.Walk.cont_of_requests",
            "VLean.K.Nested.Walk.npWalkField_of_request",
        ],
        "Proof.K.Nested.Walk.Frames": [
            "VLean.K.Nested.Walk.npWalkTele_of_request",
            "VLean.K.Nested.Walk.nodup_of",
            "VLean.K.Nested.Walk.npWalkCtors_of_request",
            "VLean.K.Nested.Walk.frame_of_facts",
            "VLean.K.Nested.Walk.push_stack",
            "VLean.K.Nested.Walk.npWalkFrame_of_request",
        ],
        "Proof.K.Nested.Walk.Groups": [
            "VLean.K.Nested.Walk.lt_gap",
            "VLean.K.Nested.Walk.bit_and",
            "VLean.K.Nested.Walk.npFvbAll_of_request",
            "VLean.K.Nested.Walk.npNotIn_of_request",
            "VLean.K.Nested.Walk.npProgScoped_of_request",
            "VLean.K.Nested.Walk.npGrpNews_of_request",
            "VLean.K.Nested.Walk.npGroupCtors_of_request",
            "VLean.K.Nested.Walk.npFrameMates_of_request",
            "VLean.K.Nested.Walk.npFilterNe_of_request",
            "VLean.K.Nested.Walk.npGrpCheck_of_request",
        ],
        "Proof.K.Nested.Walk.Literal": [
            "VLean.K.Nested.Walk.Outside.scope",
            "VLean.K.Nested.Walk.from_index",
            "VLean.K.Nested.Walk.strip_short",
            "VLean.K.Nested.Walk.closed_at",
            "VLean.K.Nested.Walk.npInstBind_of_request",
            "VLean.K.Nested.Walk.npInstLit_of_request",
            "VLean.K.Nested.Walk.npKeyAt_of_request",
            "VLean.K.Nested.Walk.npCrest_of_request",
            "VLean.K.Nested.Walk.npU4_of_request",
        ],
        "Proof.K.Nested.Walk.Sites": [
            "VLean.K.Nested.Walk.pred_index",
            "VLean.K.Nested.Walk.site_none",
            "VLean.K.Nested.Walk.site_head",
            "VLean.K.Nested.Walk.npSite_of_request",
            "VLean.K.Nested.Walk.npSites_of_request",
        ],
        "Proof.K.Nested.Publication": [
            "VLean.K.Nested.Publication.active_published",
            "VLean.K.Nested.Publication.source_rank",
            "VLean.K.Nested.Publication.declaration_published",
            "VLean.K.Nested.Publication.rule_published",
        ],
        "Proof.K.Nested.Publication.Root": [
            "VLean.K.Nested.Publication.forall₂_snoc",
            "VLean.K.Nested.Publication.take_succ",
            "VLean.K.Nested.Publication.split_state",
            "VLean.K.Nested.Publication.rowDigest_length",
            "VLean.K.Nested.Publication.ctors_open",
            "VLean.K.Nested.Publication.block_length",
            "VLean.K.Nested.Publication.members_open",
            "VLean.K.Nested.Publication.root_opens",
        ],
        "Proof.K.Nested.Publication.Binding": [
            "VLean.K.Nested.Publication.MemberOpens.binds",
            "VLean.K.Nested.Publication.RootOpens.binds",
        ],
        "Proof.K.Nested.Publication.Complete": [
            "VLean.K.Nested.Publication.recursor_rows_below",
            "VLean.K.Nested.Publication.rule_rows_below",
            "VLean.K.Nested.Publication.admission_of_header",
            "VLean.K.Nested.Publication.recursor_rows",
            "VLean.K.Nested.Publication.rule_rows",
            "VLean.K.Nested.Publication.original_count",
            "VLean.K.Nested.Publication.members_le",
            "VLean.K.Nested.Publication.entries_published",
        ],
        "Proof.K.Nested.Formation.Containers": [
            "VLean.K.Nested.Formation.containerTerms",
            "VLean.K.Nested.Formation.resultTerms",
            "VLean.K.Nested.Formation.constructorNames",
            "VLean.K.Nested.Formation.classSource",
        ],
        "Proof.K.Nested.Formation.Recursors": [
            "VLean.K.Nested.Formation.formed_of_header",
            "VLean.K.Nested.Formation.formed_of_certified",
        ],
        "Proof.K.Nested.Formation.Installed": [
            "VLean.K.Nested.Formation.projectionTables",
            "VLean.K.Nested.Formation.installed_of_header",
        ],
        "Proof.K.Nested.Formation.MinorSlots": [
            "VLean.K.Nested.Formation.visited",
            "VLean.K.Nested.Formation.minorSlot",
            "VLean.K.Nested.Formation.generatorCounts",
            "VLean.K.Nested.Formation.minorAt",
            "VLean.K.Nested.Formation.counts",
            "VLean.K.Nested.Formation.selectionRows",
        ],
        "Proof.K.Nested.SlotEquality": [
            "VLean.K.Nested.SlotEquality.of_injective",
        ],
        "Proof.K.Nested.Formation.WalkTables": [
            "VLean.K.Nested.Formation.WalkTables.walkChecks_of_formation",
            "VLean.K.Nested.Formation.WalkTables.shape_lps",
            "VLean.K.Nested.Formation.WalkTables.members_ne_nil",
            "VLean.K.Nested.Formation.WalkTables.typeOf_constructor",
            "VLean.K.Nested.Formation.WalkTables.ctorList_of_member",
            "VLean.K.Nested.Formation.WalkTables.outside_of_header",
            "VLean.K.Nested.Formation.WalkTables.outside_of_batch",
        ],
        "Proof.K.Nested.Formation.WalkTables.Placeholders": [
            "VLean.K.Nested.Formation.WalkTables.hdrPlaceholders_active",
            "VLean.K.Nested.Formation.WalkTables.header_placeholders",
        ],
        "Proof.K.Family.Direct": [
            "VLean.K.Family.Direct.Checks.of_layout",
            "VLean.K.Family.Direct.items_read",
            "VLean.K.Family.Direct.entry_indices",
            "VLean.K.Family.Direct.entry_names",
            "VLean.K.ExportCore.ActiveRow.direct_step",
            "VLean.K.ExportCore.ActiveRow.direct_admission",
            "VLean.K.ExportCore.ActiveRow.direct_admission_named",
        ],
        "Proof.K.Family.Direct.Published": [
            "VLean.K.Family.Direct.published_records",
            "VLean.K.Family.Direct.bound_family",
        ],
        "Proof.K.Family.Direct.Witness": [
            "VLean.K.Family.Direct.loop_satisfiable",
        ],
        "Proof.K.Family.Fields": [
            "VLean.K.Family.Fields.Checks.of_inventory",
            "VLean.K.Family.Fields.Checks.fields",
            "VLean.K.Family.Fields.Checks.comparisons",
            "VLean.K.Family.Fields.Checks.contains",
            "VLean.K.Family.Fields.Visible.of_distinct",
            "VLean.K.Family.Fields.Reading.nil",
            "VLean.K.Family.Fields.Reading.snoc",
            "VLean.K.Family.Fields.reading_of_request",
            "VLean.K.Family.Fields.Reading.fieldSorts",
            "VLean.K.Family.Fields.Reading.fieldSorts_erasable",
            "VLean.K.Family.Fields.Reading.fieldSorts_some",
            "VLean.K.Family.Fields.fieldSorts_of_request",
            "VLean.K.Family.Fields.fieldSorts_of_batch",
        ],
        "Proof.K.Family.Fields.Import": [
            "VLean.K.Family.Fields.LevelFact.unique",
            "VLean.K.Family.Fields.LevelFact.not_judgment",
            "VLean.K.Family.Fields.importedLeq",
            "VLean.K.Family.Fields.levelMeaning_of_export",
        ],
        "Proof.K.Family.Fields.Compare": [
            "VLean.K.Family.Fields.levelReads_of_batch",
            "VLean.K.Family.Fields.kind_ne",
            "VLean.K.Family.Fields.node",
            "VLean.K.Family.Fields.not_imax",
            "VLean.K.Family.Fields.le_of_difference",
            "VLean.K.Family.Fields.comparison_bound",
            "VLean.K.Family.Fields.comparison_offsets",
            "VLean.K.Family.Fields.leq_of_request",
        ],
        "Proof.K.Family.Constructors": [
            "VLean.K.Family.Constructors.Checks.setting",
            "VLean.K.Family.Constructors.Checks.operators",
            "VLean.K.Family.Constructors.Checks.shift",
            "VLean.K.Family.Constructors.SlotAt.closed",
            "VLean.K.Family.Constructors.entries_eq",
            "VLean.K.Family.Constructors.entries_map",
            "VLean.K.Family.Constructors.slots_nodup",
            "VLean.K.Family.Constructors.digests_nodup",
            "VLean.K.Family.Constructors.nodup_map",
            "VLean.K.Family.Constructors.types_closed",
            "VLean.K.Family.Constructors.BlockAt.decoded",
            "VLean.K.Family.Constructors.decoded_of_direct",
            "VLean.K.Family.Constructors.decoded_of_prop",
            "VLean.K.Family.Constructors.decoded_of_request",
            "VLean.K.Family.Constructors.Decoded.direct",
            "VLean.K.Family.Constructors.Decoded.familyStep",
        ],
        "Proof.K.Family.Constructors.Loop": [
            "VLean.K.Family.Constructors.loop_cases",
            "VLean.K.Family.Constructors.loop_of_request",
            "VLean.K.Family.Constructors.whole_of_closing",
            "VLean.K.Family.Constructors.Whole.slots_nodup",
        ],
        "Proof.K.Family.Constructors.Field": [
            "VLean.K.Family.Constructors.indMember_levels",
            "VLean.K.Family.Constructors.occurs_levels",
            "VLean.K.Family.Constructors.rank_lt",
            "VLean.K.Family.Constructors.fieldOk_of_request",
        ],
        "Proof.K.Family.Constructors.Witness": [
            "VLean.K.Family.Constructors.fieldReads_satisfiable",
            "VLean.K.Family.Constructors.nameReads_satisfiable",
        ],
        "Proof.K.Nested.Formation.Syntax": [
            "VLean.K.Nested.Formation.Syntax.slot_syntax",
            "VLean.K.Nested.Formation.Syntax.recursor_arity",
            "VLean.K.Nested.Formation.Syntax.formation_syntax",
            "VLean.K.Nested.Formation.Syntax.recursor_syntax",
            "VLean.K.Nested.Formation.Syntax.bounds_of_header",
            "VLean.K.Nested.Formation.Syntax.bounds_of_read",
        ],
        "Proof.K.Nested.Formation.Closing": [
            "VLean.K.Nested.Formation.seedReads",
            "VLean.K.Nested.Formation.gateClauses",
            "VLean.K.Nested.Formation.scope_of_header",
            "VLean.K.Nested.Formation.closeCertificate",
        ],
        "Proof.K.Nested.Formation.Traversal": [
            "VLean.K.Nested.Formation.frameLengths",
            "VLean.K.Nested.Formation.ctorAt_list",
            "VLean.K.Nested.Formation.emptyStack",
            "VLean.K.Nested.Formation.present",
            "VLean.K.Nested.Formation.walkOfSteps",
        ],
        "Proof.K.Nested.Formation.Steps": [
            "VLean.K.Nested.Formation.stackKeys",
            "VLean.K.Nested.Formation.ctorNormalization",
            "VLean.K.Nested.Formation.walkIndex",
            "VLean.K.Nested.Formation.walkNamed",
            "VLean.K.Nested.Formation.walkNorm",
        ],
        "Proof.K.Nested.Formation.Selection": [
            "VLean.K.Nested.Formation.identity_of_decoder",
            "VLean.K.Nested.Formation.selectOutside",
            "VLean.K.Nested.Formation.selection",
        ],
        "Proof.K.Nested.Formation.Names": [
            "VLean.K.Nested.Formation.fields_of_names",
            "VLean.K.Nested.Formation.fields_of_header",
            "VLean.K.Nested.Formation.fields_of_named",
        ],
        "Proof.K.Nested.Formation.Names.Reading": [
            "VLean.K.Nested.Formation.Names.reads_suffixed",
            "VLean.K.Nested.Formation.Names.nameAt_extends",
            "VLean.K.Nested.Formation.Names.slotLabels_eq",
            "VLean.K.Nested.Formation.Names.labels_of_slots",
        ],
        "Proof.K.Nested.Formation.Names.Slots": [
            "VLean.K.Nested.Formation.Names.SlotName.unique",
            "VLean.K.Nested.Formation.Names.rec_header",
            "VLean.K.Nested.Formation.Names.suffix_header",
            "VLean.K.Nested.Formation.Names.headRow_of_inner",
            "VLean.K.Nested.Formation.Names.headRow_of_entry",
            "VLean.K.Nested.Formation.Names.HeadRow.active",
            "VLean.K.Nested.Formation.Names.HeadRow.slotName",
            "VLean.K.Nested.Formation.Names.HeadRow.original",
            "VLean.K.Nested.Formation.Names.HeadRow.auxiliary",
            "VLean.K.Nested.Formation.Names.recursorNames",
        ],
        "Proof.K.Nested.Formation.Names.Flags": [
            "VLean.K.Nested.Formation.Names.exported_info",
            "VLean.K.Nested.Formation.Names.Interface.flag_eq",
            "VLean.K.Nested.Formation.Names.info_of_entry",
            "VLean.K.Nested.Formation.Names.interface_of_info",
            "VLean.K.Nested.Formation.Names.recordFlag_false",
            "VLean.K.Nested.Formation.Names.ReadsFlags.false",
            "VLean.K.Nested.Formation.Names.readsFlags_false",
        ],
        "Proof.K.Family.Visibility": [
            "VLean.K.Family.Visibility.constructor_of_chain",
            "VLean.K.Family.Visibility.fields_below",
            "VLean.K.Family.Visibility.visible_of_row",
            "VLean.K.Family.Visibility.fields_request",
            "VLean.K.Family.Visibility.fieldSorts_of_row",
            "VLean.K.Family.Visibility.fieldSorts_of_batch",
        ],
        "Proof.K.Family.Tele": [
            "VLean.K.Family.Tele.Checks.of_judgments",
            "VLean.K.Family.Tele.Checks.parts",
            "VLean.K.Family.Tele.Support.of_batch",
            "VLean.K.Family.Tele.Pinned.of_names",
            "VLean.K.Family.Tele.Telescope.split",
            "VLean.K.Family.Tele.Opened.independent",
            "VLean.K.Family.Tele.Support.of_checked_batch",
            "VLean.K.Family.Tele.opens_of_checked_batch",
            "VLean.K.Family.Tele.formed_of_checked_batch",
        ],
        "Proof.K.Family.Recursive": [
            "VLean.K.Family.Recursive.Checks.helpers",
            "VLean.K.Family.Recursive.folds",
            "VLean.K.Family.Recursive.mutual_fields",
            "VLean.K.Family.Recursive.single_fold",
            "VLean.K.Family.Recursive.recursive_fields",
            "VLean.K.Family.Recursive.positive_of_fold",
            "VLean.K.Family.Recursive.strict_positivity",
        ],
        "Proof.K.Family.Recursive.Witness": [
            "VLean.K.Family.Recursive.premises_satisfiable",
            "VLean.K.Family.Recursive.negative_domain_refused",
        ],
        "Proof.K.Nested.Formation.WalkView": [
            "VLean.K.Nested.Formation.WalkView.walkView",
            "VLean.K.Nested.Formation.WalkView.walkView_of_header",
        ],
        "Proof.K.Nested.Formation.WalkView.Fields": [
            "VLean.K.Nested.Formation.WalkView.Lookups.of_outside",
            "VLean.K.Nested.Formation.WalkView.table_of_source",
            "VLean.K.Nested.Formation.WalkView.table_of_block",
            "VLean.K.Nested.Formation.WalkView.table_of_lists",
            "VLean.K.Nested.Formation.WalkView.family_of_request",
            "VLean.K.Nested.Formation.WalkView.ctor_of_request",
            "VLean.K.Nested.Formation.WalkView.container_of_request",
        ],
        "Proof.K.Nested.Formation.WalkView.Witness": [
            "VLean.K.Nested.Formation.WalkView.premises_satisfiable",
        ],
        "Proof.K.Nested.Formation.SelectionTables": [
            "VLean.K.Nested.Formation.SelectionTables.outside_of_fields",
            "VLean.K.Nested.Formation.SelectionTables.class_openers",
            "VLean.K.Nested.Formation.SelectionTables.openers_of_members",
            "VLean.K.Nested.Formation.SelectionTables.header_of_row",
            "VLean.K.Nested.Formation.SelectionTables.cls_of_row",
            "VLean.K.Nested.Formation.SelectionTables.fields_of_formed",
            "VLean.K.Nested.Formation.SelectionTables.fields_of_batch",
        ],
        "Proof.K.Nested.Formation.SelectionTables.TargetHoles": [
            "VLean.K.Nested.Formation.SelectionTables.targetHoles_length",
            "VLean.K.Nested.Formation.SelectionTables.targetHole_of_member",
            "VLean.K.Nested.Formation.SelectionTables.shifted_former",
            "VLean.K.Nested.Formation.SelectionTables.header_targetHoles",
        ],
        "Proof.K.Nested.Formation.Distinct": [
            "VLean.K.Nested.Formation.ReadsAddresses.of_eq",
            "VLean.K.Nested.Formation.published_opens",
            "VLean.K.Nested.Formation.entries_published_width",
            "VLean.K.Nested.Formation.located_of_header",
            "VLean.K.Nested.Formation.indices_nodup_of_reads",
            "VLean.K.Nested.Formation.indices_nodup",
            "VLean.K.Nested.Formation.bound_of_header",
            "VLean.K.Nested.Formation.recorded_of_header",
        ],
        "Proof.K.Nested.Formation.Distinct.History": [
            "VLean.K.History.Batch.local_addresses",
            "VLean.K.History.Batch.nested_indices_nodup",
            "VLean.K.History.Batch.nested_bound",
            "VLean.K.History.Batch.nested_recorded",
        ],
        "Proof.K.Nested.Formation.Distinct.Positions": [
            "VLean.K.Nested.Formation.Distinct.code_injective",
            "VLean.K.Nested.Formation.Distinct.placements_constants",
            "VLean.K.Nested.Formation.Distinct.positions_nodup",
            "VLean.K.Nested.Formation.Distinct.Opens.unique",
            "VLean.K.Nested.Formation.Distinct.Located.unique",
            "VLean.K.Nested.Formation.Distinct.nodup_of_located",
            "VLean.K.Nested.Formation.Distinct.bound_of_located",
        ],
        "Proof.K.Nested.Formation.Progress": [
            "VLean.K.Nested.Formation.walkOutside",
            "VLean.K.Nested.Formation.traversal",
        ],
        "Proof.K.Nested.Formation.Certificate": [
            "VLean.K.Nested.Formation.viewInputs",
            "VLean.K.Nested.Formation.certificate_of_header",
            "VLean.K.Nested.Formation.certificate_of_certified",
        ],
        "Proof.K.Nested.Formation.Admission": [
            "VLean.K.Nested.Formation.public_labels",
            "VLean.K.Nested.Formation.public_names",
            "VLean.K.History.Admitted.nested_newNames",
            "VLean.K.History.Batch.nested_labeling",
            "VLean.K.History.Batch.nested_admitted_of_labeling",
            "VLean.K.History.Batch.nested_admitted",
        ],
        "Proof.K.Nested.Formation.Declared": [
            "VLean.K.Nested.Formation.address_width",
            "VLean.K.Nested.Formation.declared_entry",
            "VLean.K.History.Batch.nested_publication",
        ],
        "Proof.K.History.Ordered": [
            "VLean.K.History.Batch.Package.Seen.extend",
            "VLean.K.History.Batch.Covered.extend",
            "VLean.K.History.Batch.Covered.members",
            "VLean.K.History.Batch.cover",
            "VLean.K.History.Batch.install_of_steps",
        ],
        "Proof.K.History.Start": [
            "VLean.K.History.Batch.ends_before",
            "VLean.K.History.Batch.available_before",
            "VLean.K.History.Batch.Covered.blocks",
            "VLean.K.History.Batch.earlier_at_start",
        ],
        "Proof.K.Family.Seal": [
            "VLean.K.Family.Seal.Members.row",
            "VLean.K.Family.Seal.Constructors.row",
            "VLean.K.Family.Seal.rows_of_seal",
            "VLean.K.Family.Seal.Rows.entry",
            "VLean.K.Family.Seal.Rows.lists",
            "VLean.K.Family.Seal.Rows.flags",
            "VLean.K.Family.Seal.Rows.placed",
            "VLean.K.Family.Seal.owned",
            "VLean.K.Family.Seal.Rows.member_listed",
            "VLean.K.Family.Seal.Rows.ctor_listed",
            "VLean.K.Family.Seal.block_of_seal",
            "VLean.K.Family.Seal.block_of_member",
            "VLean.K.Family.Seal.block_of_ctor",
        ],
        "Proof.K.Family.Member": [
            "VLean.K.Family.Member.Support.of_batch",
            "VLean.K.Family.Member.Support.of_checked_batch",
            "VLean.K.Family.Member.active_of_row",
            "VLean.K.Family.Member.active_of_target",
            "VLean.K.Family.Member.active_of_context",
            "VLean.K.Family.Member.layout_shape",
            "VLean.K.Family.Member.member_check",
            "VLean.K.Family.Member.single_member",
            "VLean.K.Family.Member.decoded_single",
        ],
        "Proof.K.Family.Recursive.Target": [
            "VLean.K.Family.Recursive.levels_length",
            "VLean.K.Family.Recursive.describes_of_row",
            "VLean.K.Family.Recursive.readsTarget",
        ],
        "Proof.K.Family.Constructor": [
            "VLean.K.Family.Constructor.Checks.of_all",
            "VLean.K.Family.Constructor.Checks.fold",
            "VLean.K.Family.Constructor.placed_of_row",
            "VLean.K.Family.Constructor.Support.of_batch",
            "VLean.K.Family.Constructor.built_of_batch",
            "VLean.K.Family.Constructor.mutual_constructor",
            "VLean.K.Family.Constructor.single_constructor",
        ],
        "Proof.K.Family.Constructor.Witness": [
            "VLean.K.Family.Constructor.premises_satisfiable",
        ],
        "Proof.K.Family.Decoded": [
            "VLean.K.Family.Decoded.reads",
            "VLean.K.Family.Decoded.decoded_of_seal",
            "VLean.K.Family.Decoded.decoded_of_member",
            "VLean.K.Family.Decoded.member_check",
            "VLean.K.Family.Decoded.mutual_family",
            "VLean.K.Family.Decoded.constructor_congr",
            "VLean.K.Family.Decoded.mutual_family_of_constructors",
        ],
        "Proof.K.Family.Decoded.Target": [
            "VLean.K.Family.Decoded.active_applied",
            "VLean.K.Family.Decoded.applied_read",
            "VLean.K.Family.Decoded.place_of_request",
            "VLean.K.Family.Decoded.rank_of_types",
            "VLean.K.Family.Decoded.target_of_request",
        ],
        "Proof.K.Family.LevelExports": [
            "VLean.K.Family.LevelExports.levelMeaning_of_imports",
            "VLean.K.Family.LevelExports.preservesEntries",
        ],
        "Proof.K.Family.LevelExports.Schedule": [
            "VLean.K.Family.LevelExports.levelMeaning_of_export_under",
            "VLean.K.Family.LevelExports.levelMeaning_of_derived",
            "VLean.K.Family.LevelExports.levelMeaning_of_prepared",
            "VLean.K.Schedule.levelMeaning",
            "VLean.K.Schedule.levelImports",
        ],
        "Proof.K.Family.LevelExports.Layout": [
            "VLean.K.Family.LevelExports.Checks.of_layout",
        ],
        "Proof.K.Family.DirectBatch": [
            "VLean.K.Family.DirectBatch.DirectBlock.steps",
            "VLean.K.Family.DirectBatch.family_step_of_active",
            "VLean.K.Family.DirectBatch.family_step_of_request",
        ],
        "Proof.K.Family.DirectBatch.Annotations": [
            "VLean.K.Family.DirectBatch.annotation_pins",
            "VLean.K.Family.DirectBatch.annotation_labels",
            "VLean.K.Family.DirectBatch.pinned_address",
            "VLean.K.Family.DirectBatch.nestedUnprotected",
            "VLean.K.Family.DirectBatch.pinned_agrees",
            "VLean.K.Family.DirectBatch.strips_congr",
            "VLean.K.Family.DirectBatch.constructor_congr",
            "VLean.K.Family.DirectBatch.direct_congr",
            "VLean.K.Family.DirectBatch.columns_typed",
        ],
        "Proof.K.Family.DirectBatch.Members": [
            "VLean.K.Family.DirectBatch.DirectBlock.entry_of_slot",
            "VLean.K.Family.DirectBatch.DirectBlock.published_type",
            "VLean.K.Family.DirectBatch.DirectBlock.declared",
            "VLean.K.Family.DirectBatch.rule_of_route",
            "VLean.K.Family.DirectBatch.occurrence_of_route",
            "VLean.K.Family.DirectBatch.active_of_row",
            "VLean.K.Family.DirectBatch.block_of_active",
            "VLean.K.Family.DirectBatch.constructor_slot",
            "VLean.K.Family.DirectBatch.exported_slot",
            "VLean.K.Family.DirectBatch.exported_address",
            "VLean.K.Family.DirectBatch.member_declared",
        ],
        "Proof.K.Family.DirectBatch.Step": [
            "VLean.K.Family.DirectBatch.Checks.setting",
            "VLean.K.Family.DirectBatch.block_of_request",
            "VLean.K.Family.DirectBatch.block_of_direct",
            "VLean.K.Family.DirectBatch.block_of_prop",
            "VLean.K.Family.DirectBatch.suffixed_of_appends",
            "VLean.K.Family.DirectBatch.DirectBlock.suffix",
            "VLean.K.Family.DirectBatch.DirectBlock.familyStep",
        ],
        "Proof.K.Family.DirectBatch.Reads": [
            "VLean.K.Family.DirectBatch.Checks.tele",
            "VLean.K.Family.DirectBatch.Checks.comparisons",
            "VLean.K.Family.DirectBatch.known_everywhere",
            "VLean.K.Family.DirectBatch.kept_all",
            "VLean.K.Family.DirectBatch.fieldReads",
        ],
        "Proof.K.Nested.Formation.Sources": [
            "VLean.K.Nested.Formation.sourceSelection_iff",
            "VLean.K.Nested.Formation.definitions_of_covers",
            "VLean.K.Nested.Formation.selected_of_covers",
            "VLean.K.Nested.Formation.sources_selected",
            "VLean.K.Nested.Formation.requestsTyped_of_history",
            "VLean.K.Nested.Formation.sources_of_history",
            "VLean.K.Nested.Formation.history_of_batch",
            "VLean.K.Nested.Formation.sources_of_batch",
        ],
        "Proof.K.Nested.Formation.Sources.Choice": [
            "VLean.K.Nested.Formation.Sources.sources_of_admits",
            "VLean.K.Nested.Formation.Sources.Covers.former",
        ],
        "Proof.K.Nested.Formation.Sources.Witness": [
            "VLean.K.Nested.Formation.Sources.selected_satisfiable",
            "VLean.K.Nested.Formation.Sources.selection_needs_types",
        ],
        "Proof.K.History.Nested": [
            "VLean.K.History.Batch.Covered.before",
            "VLean.K.History.Batch.annotationPins",
            "VLean.K.History.Batch.sourceData",
            "VLean.K.History.Batch.source_facts",
            "VLean.K.History.Batch.sources_at_start",
        ],
        "Proof.K.History.Origins": [
            "VLean.K.History.origins_of_admits",
            "VLean.K.History.Admitted.bound_origin",
            "VLean.K.History.Batch.former_code",
            "VLean.K.History.Batch.constructor_code",
            "VLean.K.History.Batch.definition_code",
            "VLean.K.History.Batch.negativeReads",
        ],
        "Proof.K.Family.Assembly.Rows": [
            "VLean.K.Family.Assembly.active_of_matches",
            "VLean.K.Family.Assembly.active_ctor",
            "VLean.K.Family.Assembly.active_visible",
            "VLean.K.Family.Assembly.rowContext",
        ],
        "Proof.K.Family.Assembly.Counts": [
            "VLean.K.Family.Assembly.sameHeads",
            "VLean.K.Family.Assembly.keyed",
            "VLean.K.Family.Assembly.countsUniverses",
            "VLean.K.Family.Assembly.countsIndices",
            "VLean.K.Family.Assembly.numIndices_read",
            "VLean.K.Family.Assembly.knownDomains",
        ],
        "Proof.K.Family.Assembly.Premises": [
            "VLean.K.Family.Assembly.Checks.members",
            "VLean.K.Family.Assembly.Checks.visible",
            "VLean.K.Family.Assembly.premises_of_row",
            "VLean.K.Family.Assembly.constructor_row",
            "VLean.K.Family.Assembly.listed_row",
        ],
        "Proof.K.Family.Assembly": [
            "VLean.K.Family.Assembly.support_of_batch",
            "VLean.K.Family.Assembly.relation_of_row",
            "VLean.K.Family.Assembly.single_of_row",
            "VLean.K.Family.Assembly.constructors_of_block",
            "VLean.K.Family.Assembly.mutual_family",
            "VLean.K.Family.Assembly.mutual_family_of_seal",
        ],
        "Proof.K.Family.Assembly.History": [
            "VLean.K.Family.Assembly.annotated_of_pinned",
            "VLean.K.Family.Assembly.mutual_family_of_history",
        ],
        "Proof.K.Family.Singleton.Constructors": [
            "VLean.K.Family.Singleton.single_entry",
            "VLean.K.Family.Singleton.shared_at",
            "VLean.K.Family.Singleton.motives_single",
            "VLean.K.Family.Singleton.minors_single",
            "VLean.K.Family.Singleton.prefix_single",
            "VLean.K.Family.Singleton.minor_eq",
            "VLean.K.Family.Singleton.Constructs.recursive",
            "VLean.K.Family.Singleton.Constructs.indexed",
            "VLean.K.Family.Singleton.ctor_active",
            "VLean.K.Family.Singleton.constructs_of_batch",
        ],
        "Proof.K.Family.Singleton.Elimination": [
            "VLean.K.Family.Singleton.ctors_single",
            "VLean.K.Family.Singleton.large_iff",
            "VLean.K.Family.Singleton.isK_iff",
            "VLean.K.Family.Singleton.elimination",
            "VLean.K.Family.Singleton.recursive_eq",
            "VLean.K.Family.Singleton.not_recursive",
        ],
        "Proof.K.Family.Singleton.Member": [
            "VLean.K.Family.Singleton.shape",
            "VLean.K.Family.Singleton.recursive_bit",
            "VLean.K.Family.Singleton.types_closed",
        ],
        "Proof.K.Family.Singleton": [
            "VLean.K.Family.Singleton.indexed_member",
            "VLean.K.Family.Singleton.recursive_member",
            "VLean.K.Family.Singleton.single_family",
            "VLean.K.Family.Singleton.single_family_step",
        ],
        "Proof.K.Family.Location.Rows": [
            "VLean.K.Family.Location.route_cases",
            "VLean.K.Family.Location.former_listed",
            "VLean.K.Family.Location.recursor_listed",
            "VLean.K.Family.Location.ctor_listed",
            "VLean.K.Family.Location.active_route",
            "VLean.K.Family.Location.slot_of_active",
            "VLean.K.Family.Location.address_of_active",
            "VLean.K.Family.Location.opens_of_active",
            "VLean.K.Family.Location.located_of_active",
            "VLean.K.Family.Location.former_located",
            "VLean.K.Family.Location.recursor_located",
            "VLean.K.Family.Location.ctor_located",
        ],
        "Proof.K.Family.Location.Block": [
            "VLean.K.Family.Location.located",
            "VLean.K.Family.Location.indices_nodup",
            "VLean.K.Family.Location.bound_of_rows",
        ],
        "Proof.K.Family.Location.Names": [
            "VLean.K.Family.Location.names_of_member",
            "VLean.K.Family.Location.labels_of_slots",
            "VLean.K.Family.Location.recursor_names",
            "VLean.K.Family.Location.recursor_names_of_named",
        ],
        "Proof.K.Family.Location.Exports": [
            "VLean.K.Family.Location.former_mem",
            "VLean.K.Family.Location.recursor_mem",
            "VLean.K.Family.Location.ctor_mem",
            "VLean.K.Family.Location.former_universes",
            "VLean.K.Family.Location.recursor_universes",
            "VLean.K.Family.Location.entry_of_slot",
            "VLean.K.Family.Location.declared_of_slot",
            "VLean.K.Family.Location.seal_of_active_member",
            "VLean.K.Family.Location.member_listed",
            "VLean.K.Family.Location.ctor_listed_of_active",
            "VLean.K.Family.Location.record_of_export",
            "VLean.K.Family.Location.slot_of_export",
            "VLean.K.Family.Location.seal_of_export",
            "VLean.K.Family.Location.declared_of_export",
        ],
        "Proof.K.Family.Location": [
            "VLean.K.History.Batch.family_labels",
            "VLean.K.History.Batch.family_indices",
            "VLean.K.History.Batch.family_names",
            "VLean.K.History.Batch.family_bound",
            "VLean.K.History.Batch.family_recorded",
            "VLean.K.History.Batch.family_recursor_names",
            "VLean.K.History.Batch.family_recursor_names_of_named",
            "VLean.K.History.Batch.family_block",
            "VLean.K.History.Batch.declared_of_package",
            "VLean.K.History.Batch.family_covered",
        ],
        "Proof.K.History.SourceTables": [
            "VLean.K.History.AtFormer.unique",
            "VLean.K.History.AtFormer.typed",
            "VLean.K.History.Origins.inductive_entry",
            "VLean.K.History.Origins.constructor_entry",
            "VLean.K.History.AtFormer.lists",
            "VLean.K.History.Batch.prior_positions",
            "VLean.K.History.Batch.source_tables",
            "VLean.K.History.Batch.source_auxiliary",
        ],
        "Proof.K.History.Prior": [
            "VLean.K.History.Batch.nested_prior",
        ],
        "Proof.K.Family.Annotations.Transport": [
            "VLean.K.Family.Annotations.opens_congr",
            "VLean.K.Family.Annotations.opens_transport",
            "VLean.K.Family.Annotations.formers_closed",
            "VLean.K.Family.Annotations.columns_closed",
            "VLean.K.Family.Annotations.columns_owned",
            "VLean.K.Family.Annotations.columns_receives",
            "VLean.K.Family.Annotations.former_kept",
            "VLean.K.Family.Annotations.ctor_kept",
            "VLean.K.Family.Annotations.indexedFormer_congr",
            "VLean.K.Family.Annotations.indexedConstructor_congr",
            "VLean.K.Family.Annotations.indexed_congr",
            "VLean.K.Family.Annotations.recursiveView_congr",
            "VLean.K.Family.Annotations.recursiveFields_congr",
            "VLean.K.Family.Annotations.recursiveConstructor_congr",
            "VLean.K.Family.Annotations.recursive_congr",
            "VLean.K.Family.Annotations.mutualView_congr",
            "VLean.K.Family.Annotations.mutualFields_congr",
            "VLean.K.Family.Annotations.mutualConstructor_congr",
            "VLean.K.Family.Annotations.mutual_params_kept",
            "VLean.K.Family.Annotations.mutual_congr",
            "VLean.K.Family.Annotations.step_congr",
        ],
        "Proof.K.Family.Annotations.Pinned": [
            "VLean.K.Family.Annotations.annotation_header",
            "VLean.K.Family.Annotations.package_apart",
            "VLean.K.Family.Annotations.pinned_package",
            "VLean.K.Family.Annotations.annotations_untyped",
            "VLean.K.Family.Annotations.package_agrees",
            "VLean.K.Family.Annotations.pinned_receives",
            "VLean.K.Family.Annotations.indexed_of_pinned",
            "VLean.K.Family.Annotations.recursive_of_pinned",
            "VLean.K.Family.Annotations.mutual_of_pinned",
            "VLean.K.Family.Annotations.step_of_pinned",
        ],
        "Proof.K.Family.Annotations": [
            "VLean.K.History.Batch.family_annotations",
            "VLean.K.History.Batch.family_indexed",
            "VLean.K.History.Batch.family_recursive",
            "VLean.K.History.Batch.family_mutual",
            "VLean.K.History.Batch.family_step",
        ],
        "Proof.K.Family.DataRank.Inventory": [
            "VLean.K.Family.DataRank.inactive_sound",
            "VLean.K.Family.DataRank.fixed_sound",
            "VLean.K.Family.DataRank.slotRequest_sound",
        ],
        "Proof.K.Family.DataRank.Request": [
            "VLean.K.Family.DataRank.slot_of_message",
            "VLean.K.Family.DataRank.slot_of_data",
            "VLean.K.Family.DataRank.slot_of_indData",
            "VLean.K.Family.DataRank.slot_of_ctorData",
            "VLean.K.Family.DataRank.slot_agrees",
        ],
        "Proof.K.Family.DataRank": [
            "VLean.K.History.Batch.indData_typed",
            "VLean.K.History.Batch.ctorData_typed",
        ],
        "Proof.K.Family.Step": [
            "VLean.K.Family.Assembly.family_step",
            "VLean.K.History.Batch.staged_step",
        ],
        "Proof.K.History.Backing": [
            "VLean.K.History.Setup.exportSeeds",
            "VLean.K.History.Batch.backing_of_schedule",
            "VLean.K.History.Batch.Backing.levels",
            "VLean.K.History.Batch.importedLeq",
        ],
        "Proof.K.History.Staged": [
            "VLean.K.History.Batch.staged_admitted",
            "VLean.K.History.Batch.staged_package",
        ],
        "Proof.K.History.NestedPackage": [
            "VLean.K.History.Batch.Package.nested_before",
            "VLean.K.History.Batch.nested_package",
        ],
        "Proof.K.Slot.CtorPositions.Row": [
            "VLean.K.Slot.CtorPositions.owner_of_request",
        ],
        "Proof.K.Slot.CtorPositions": [
            "VLean.K.Slot.CtorPositions.absorb_functional",
            "VLean.K.Slot.CtorPositions.Owner.child_unique",
            "VLean.K.Slot.CtorPositions.Owner.located",
            "VLean.K.Slot.CtorPositions.table_length",
            "VLean.K.Slot.CtorPositions.size_le_of_bound",
            "VLean.K.Slot.CtorPositions.requested_lt_size",
            "VLean.K.Slot.CtorPositions.positions_of_unique",
            "VLean.K.History.Batch.ctor_owner",
            "VLean.K.History.Batch.ctor_owner_codes",
            "VLean.K.History.Batch.table_positions",
            "VLean.K.History.Batch.ctor_positions",
        ],
        "Proof.K.History.Direct.Roles": [
            "VLean.K.History.Direct.role_of_slot",
        ],
        "Proof.K.History.Direct.Names": [
            "VLean.K.History.Direct.entries_named",
            "VLean.K.History.Direct.label_named",
            "VLean.K.History.Direct.named_of_label",
            "VLean.K.History.Direct.withTypes_named",
            "VLean.K.History.Direct.staged_named",
            "VLean.K.History.Direct.columns_named",
            "VLean.K.History.Direct.empty_named",
            "VLean.K.History.Direct.direct_named",
            "VLean.K.History.Direct.recursive_named",
        ],
        "Proof.K.History.Direct.Block": [
            "VLean.K.History.Direct.Decoded.block_of_label",
            "VLean.K.History.Direct.Decoded.direct_of_label",
            "VLean.K.History.Direct.Decoded.labels",
            "VLean.K.History.Direct.Decoded.active",
            "VLean.K.History.Direct.Decoded.ranks",
            "VLean.K.History.Direct.Decoded.bound",
            "VLean.K.History.Direct.Decoded.recorded",
            "VLean.K.History.Direct.Decoded.indices",
            "VLean.K.History.Direct.Decoded.names",
            "VLean.K.History.Direct.Decoded.types",
            "VLean.K.History.Direct.Decoded.declares",
            "VLean.K.Family.DirectBatch.DirectBlock.slot_of_mem",
            "VLean.K.History.Direct.block_of_package",
        ],
        "Proof.K.History.Direct": [
            "VLean.K.History.Direct.Decoded.pinnedStep",
            "VLean.K.History.Direct.Decoded.Staged.of_below",
            "VLean.K.History.Direct.Decoded.familyStep",
            "VLean.K.History.Direct.direct_admitted",
            "VLean.K.History.Direct.direct_package",
        ],
        "Proof.K.History.Quotient.Spans": [
            "VLean.K.History.Quotient.span_request",
        ],
        "Proof.K.History.Quotient.Locality": [
            "VLean.K.History.Locality.template_closed",
            "VLean.K.History.Locality.former_kept",
            "VLean.K.History.Locality.ctor_kept",
            "VLean.K.History.Locality.quotientStep",
        ],
        "Proof.K.History.Quotient.Members": [
            "VLean.K.History.Quotient.member_opening",
            "VLean.K.History.Quotient.eq_name",
            "VLean.K.History.Quotient.member_name",
            "VLean.K.History.Quotient.canonical_of_typed",
            "VLean.K.History.Quotient.quotient_at",
            "VLean.K.History.Quotient.template_of_mem",
            "VLean.K.History.Quotient.type_of_mem",
            "VLean.K.History.Quotient.arity_of_part",
            "VLean.K.History.Quotient.declared_of_mem",
            "VLean.K.History.Quotient.recorded",
            "VLean.K.History.Quotient.newNames",
        ],
        "Proof.K.History.Quotient.Row": [
            "VLean.K.History.Batch.quotient_premises",
            "VLean.K.History.Batch.quotient_record",
            "VLean.K.History.Batch.quotient_type_read",
            "VLean.K.History.Batch.quotient_address",
            "VLean.K.History.Batch.quotient_index",
            "VLean.K.History.Batch.quotient_admission",
        ],
        "Proof.K.History.Quotient": [
            "VLean.K.History.Batch.Package.quotient_seen",
            "VLean.K.History.Batch.Package.quotient_reuse",
            "VLean.K.History.Batch.Package.quotient_rank",
            "VLean.K.History.Batch.quotient_step",
            "VLean.K.History.Batch.stepAt_of_grouped",
        ],
        "Proof.K.Nested.Formation.SourceRanks": [
            "VLean.K.Nested.Formation.earlierSlot_of_type",
            "VLean.K.Nested.Formation.earlierSlot_of_live",
            "VLean.K.Nested.Formation.earlierSlot_of_viewAny",
            "VLean.K.Nested.Formation.earlierSlot_of_viewDefn",
            "VLean.K.Nested.Formation.earlierSlot_of_viewInd",
            "VLean.K.Nested.Formation.earlierSlot_of_viewCtor",
            "VLean.K.Nested.Formation.untyped_of_blkCtorFCtor",
            "VLean.K.Nested.Formation.earlierSlot_of_viewFCtor",
            "VLean.K.Nested.Formation.sourceRanks_of_span",
        ],
        "Proof.K.Nested.Formation.Window": [
            "VLean.K.Nested.Formation.Sources.mem_window",
            "VLean.K.Nested.Formation.Sources.record_in_window",
            "VLean.K.Nested.Formation.Sources.selected_window",
        ],
        "Proof.K.Slot.FamilyIds.Rows": [
            "VLean.K.Slot.FamilyIds.gated_sound",
            "VLean.K.Slot.FamilyIds.row_of_contains",
            "VLean.K.Slot.FamilyIds.selector_bit",
            "VLean.K.Slot.FamilyIds.port_of_event",
            "VLean.K.Slot.FamilyIds.provider_of_request",
            "VLean.K.Slot.FamilyIds.consumer_of_provided",
            "VLean.K.Slot.FamilyIds.bus_checked",
            "VLean.K.Slot.FamilyIds.absorbed",
        ],
        "Proof.K.Slot.FamilyIds.Coordinates": [
            "VLean.K.Slot.FamilyIds.index_small",
            "VLean.K.Slot.FamilyIds.Place.small",
            "VLean.K.Slot.FamilyIds.coordinates_small",
        ],
        "Proof.K.Slot.FamilyIds.Fold": [
            "VLean.K.Slot.FamilyIds.Before.ne",
            "VLean.K.Slot.FamilyIds.Before.trans",
            "VLean.K.Slot.FamilyIds.message_inj",
            "VLean.K.Slot.FamilyIds.same_flag",
            "VLean.K.Slot.FamilyIds.step_order",
            "VLean.K.Slot.FamilyIds.step_message",
            "VLean.K.Slot.FamilyIds.item_row",
            "VLean.K.Slot.FamilyIds.Fold.step",
            "VLean.K.Slot.FamilyIds.fold_of_request",
            "VLean.K.Slot.FamilyIds.given",
            "VLean.K.Slot.FamilyIds.reach",
            "VLean.K.Slot.FamilyIds.root_unique",
        ],
        "Proof.K.Slot.FamilyIds.Members": [
            "VLean.K.Slot.FamilyIds.Named.eq",
            "VLean.K.Slot.FamilyIds.Named.snoc",
            "VLean.K.Slot.FamilyIds.HasName.eq",
            "VLean.K.Slot.FamilyIds.kind_name",
            "VLean.K.Slot.FamilyIds.kind_head",
            "VLean.K.Slot.FamilyIds.rules_named",
            "VLean.K.Slot.FamilyIds.kind_output",
            "VLean.K.Slot.FamilyIds.member_in_root",
        ],
        "Proof.K.Slot.FamilyIds.Address": [
            "VLean.K.Slot.FamilyIds.Item.Opens.eq",
            "VLean.K.Slot.FamilyIds.Fold.eq",
            "VLean.K.Slot.FamilyIds.Fold.unique",
            "VLean.K.Slot.FamilyIds.Names.eq",
            "VLean.K.Slot.FamilyIds.place_open",
            "VLean.K.Slot.FamilyIds.places_headers",
            "VLean.K.Slot.FamilyIds.place_address",
            "VLean.K.Slot.FamilyIds.place_names",
        ],
        "Proof.K.Slot.FamilyIds.Local": [
            "VLean.K.Slot.FamilyIds.air_at",
            "VLean.K.Slot.FamilyIds.family_public",
            "VLean.K.Slot.FamilyIds.place_public",
            "VLean.K.Slot.FamilyIds.route_names",
        ],
        "Proof.K.Slot.FamilyIds.Export": [
            "VLean.K.Slot.FamilyIds.head_name",
            "VLean.K.Slot.FamilyIds.head_named",
            "VLean.K.Slot.FamilyIds.direct_named",
            "VLean.K.Slot.FamilyIds.family_named",
            "VLean.K.Slot.FamilyIds.nested_named",
            "VLean.K.Slot.FamilyIds.export_named",
        ],
        "Proof.K.Slot.FamilyIds.Import": [
            "VLean.K.Slot.FamilyIds.import_public",
            "VLean.K.Slot.FamilyIds.grouped_of_code",
            "VLean.K.Slot.FamilyIds.export_names",
            "VLean.K.Slot.FamilyIds.plan_named",
            "VLean.K.Slot.FamilyIds.import_named",
        ],
        "Proof.K.Slot.FamilyIds": [
            "VLean.K.Slot.FamilyIds.slot_names",
            "VLean.K.History.Batch.familyIds",
        ],
        "Proof.K.History.Window": [
            "VLean.K.History.Batch.requested_of_ranks",
            "VLean.K.History.Batch.rank_of_visible",
            "VLean.K.History.Batch.negative_window",
        ],
        "Proof.K.History.RankReads": [
            "VLean.K.History.Batch.count_of_record",
            "VLean.K.History.Batch.count_of_slot",
            "VLean.K.History.Batch.pending_of_observed",
            "VLean.K.History.Batch.below_at_end",
        ],
        "Proof.K.History.Installation": [
            "VLean.K.History.Batch.Trace.grows",
            "VLean.K.History.Batch.forget",
            "VLean.K.History.Batch.tracking_supplies",
            "VLean.K.History.Batch.tracking_conditions",
            "VLean.K.History.Batch.tracking_quotient",
            "VLean.K.History.Batch.step_with_trace",
            "VLean.K.History.Batch.complete_with_trace",
            "VLean.K.History.Batch.PackageChecks.common",
            "VLean.K.History.Batch.PackageChecks.owner",
            "VLean.K.History.Batch.PackageChecks.reuse",
            "VLean.K.History.Batch.PackageChecks.evidence",
            "VLean.K.History.Batch.PackageChecks.directEvidence",
            "VLean.K.History.Batch.direct_rows",
            "VLean.K.History.Batch.staged_rows",
            "VLean.K.History.Batch.PackageChecks.fields",
            "VLean.K.History.Batch.metadata_of_history",
            "VLean.K.History.Batch.conditions_of_observed",
            "VLean.K.History.Batch.step_of_packages",
            "VLean.K.History.Batch.install_of_packages",
        ],
        "Proof.EndToEnd.Readback.Recursors.Link": [
            "VLean.EndToEnd.Recursors.suffix_injective",
            "VLean.EndToEnd.Recursors.Width.unique",
            "VLean.EndToEnd.Recursors.AtRole.unique",
            "VLean.EndToEnd.Recursors.Link.disjoint",
            "VLean.EndToEnd.Recursors.Link.parent_unique",
            "VLean.EndToEnd.Recursors.Link.child_unique",
        ],
        "Proof.K.Slot.FamilyIds.Arity": [
            "VLean.K.Slot.FamilyIds.Arity.eq",
            "VLean.K.Slot.FamilyIds.route_arity",
            "VLean.K.Slot.FamilyIds.arity_of_slot",
            "VLean.K.History.Batch.member_arity",
        ],
        "Proof.EndToEnd.Readback.Recursors.Assignment": [
            "VLean.EndToEnd.Recursors.initial_cases",
            "VLean.EndToEnd.Recursors.initial_injective",
            "VLean.EndToEnd.Recursors.initial_pinned",
            "VLean.EndToEnd.Recursors.assign",
        ],
        "Proof.EndToEnd.Readback.Recursors.Direct": [
            "VLean.EndToEnd.Recursors.Direct.header_requested",
            "VLean.EndToEnd.Recursors.Direct.header_row",
            "VLean.EndToEnd.Recursors.Direct.links",
            "VLean.EndToEnd.Recursors.Direct.suffix_of_links",
        ],
        "Proof.EndToEnd.Readback.Recursors.Direct.Row": [
            "VLean.EndToEnd.Recursors.Direct.link_of_root",
            "VLean.EndToEnd.Recursors.Direct.site_opening",
            "VLean.EndToEnd.Recursors.Direct.root_opening",
            "VLean.EndToEnd.Recursors.Direct.link_of_row",
        ],
        "Proof.EndToEnd.Readback.Recursors.Labels": [
            "VLean.EndToEnd.Recursors.Base.cases_name",
            "VLean.EndToEnd.Recursors.Base.normal",
            "VLean.EndToEnd.Recursors.Base.recursor",
            "VLean.EndToEnd.Recursors.Base.injective_nameAt",
            "VLean.EndToEnd.Recursors.Base.reserved",
        ],
        "Proof.EndToEnd.Readback.Recursors.Nested": [
            "VLean.K.History.Batch.nested_link",
            "VLean.K.History.Batch.nested_names",
        ],
        "Proof.EndToEnd.Readback.Recursors.Pins": [
            "VLean.EndToEnd.Pins.address_prefix",
            "VLean.EndToEnd.Pins.not_child",
        ],
        "Proof.EndToEnd.Readback.Recursors.Staged": [
            "VLean.EndToEnd.Recursors.member_link",
            "VLean.K.History.Batch.slots_linked",
            "VLean.K.History.Batch.staged_links",
            "VLean.K.History.Batch.staged_suffix",
        ],
        "Proof.EndToEnd.Readback.Recursors.Staged.Width": [
            "VLean.EndToEnd.Recursors.path_absorbs",
            "VLean.EndToEnd.Recursors.seal_header",
            "VLean.EndToEnd.Recursors.seal_root",
            "VLean.EndToEnd.Recursors.member_root",
        ],
        "Proof.EndToEnd.Readback.Wrappers": [
            "VLean.EndToEnd.Pins.wrapper_labels",
            "VLean.EndToEnd.Pins.wrapper_matches",
            "VLean.EndToEnd.Pins.wrapper_matches_of_name",
            "VLean.EndToEnd.Pins.wrapper_authentic",
        ],
        "Proof.EndToEnd.Readback.Wrappers.Decode": [
            "VLean.EndToEnd.Pins.head_limbs",
            "VLean.EndToEnd.Pins.levelAt_reads",
            "VLean.EndToEnd.Pins.levelsAt_reads",
            "VLean.EndToEnd.Pins.exprAt_reads",
        ],
        "Proof.EndToEnd.Readback.Wrappers.Definitions": [
            "VLean.EndToEnd.Pins.wrapperTable_checked",
            "VLean.EndToEnd.Pins.optParam_definition",
            "VLean.EndToEnd.Pins.outParam_definition",
            "VLean.EndToEnd.Pins.semiOutParam_definition",
            "VLean.EndToEnd.Pins.eagerReduce_definition",
        ],
        "Proof.EndToEnd.Readback.Wrappers.Model": [
            "VLean.EndToEnd.Pins.definition_binding",
            "VLean.EndToEnd.Pins.wrapper_exists",
            "VLean.EndToEnd.Pins.wrapper_premises",
            "VLean.EndToEnd.Pins.swapped_name",
            "VLean.EndToEnd.Pins.changed_row",
        ],
        "Proof.EndToEnd.Readback.Wrappers.Points": [
            "VLean.EndToEnd.Pins.Traced.of_check",
            "VLean.EndToEnd.Pins.Traced.point",
            "VLean.EndToEnd.Pins.Traced.definition",
        ],
        "Proof.EndToEnd.Readback.Wrappers.SetupModel": [
            "VLean.EndToEnd.Pins.setup_exists",
        ],
        "Proof.K.Family.Parent": [
            "VLean.K.Family.Parent.ctor_routes",
            "VLean.K.Family.Parent.listed_active",
            "VLean.K.Family.Parent.PairAt.former_unique",
            "VLean.K.History.Batch.ctor_parent",
            "VLean.K.History.Batch.code_of_pair",
            "VLean.K.History.Batch.pair_of_owner",
            "VLean.K.History.Batch.earlierConstructors",
            "VLean.K.History.Batch.earlierConstructors_of_ids",
        ],
        "Proof.K.Family.Parent.Address": [
            "VLean.K.Family.Parent.Payload.unique",
            "VLean.K.Family.Parent.Block.placed",
            "VLean.K.Family.Parent.paired_of_placed",
        ],
        "Proof.K.Family.Parent.BlockDigest": [
            "VLean.K.Family.Parent.BlockDigest.index_unique",
            "VLean.K.Family.Parent.BlockDigest.form_of_request",
            "VLean.K.Family.Parent.BlockDigest.block_unique",
        ],
        "Proof.K.Family.Parent.ExprDigest": [
            "VLean.K.ClosedExpr.record_descent",
            "VLean.K.ClosedExpr.expr_unique",
        ],
        "Proof.K.Family.Parent.Interface": [
            "VLean.K.Family.Parent.row_of_request",
            "VLean.K.Family.Parent.interface_unique",
        ],
        "Proof.K.Family.Parent.Inventory": [
            "VLean.K.Family.Parent.active_block",
            "VLean.K.Family.Parent.active_with",
        ],
        "Proof.K.Family.Parent.LevelDigest": [
            "VLean.K.LevelHash.level_unique",
            "VLean.K.LevelHash.levels_unique",
        ],
        "Proof.K.Family.Parent.Local": [
            "VLean.K.Family.Parent.staged_parent",
            "VLean.K.Family.Parent.direct_parent",
        ],
        "Proof.K.Family.Parent.Nested": [
            "VLean.K.Family.Parent.blockHashes",
            "VLean.K.Family.Parent.nested_parent",
        ],
        "Proof.K.Family.RecData": [
            "VLean.K.History.Batch.recData_typed",
            "VLean.K.History.Batch.recK_typed",
            "VLean.K.History.Batch.recData_typed_at_end",
            "VLean.K.History.Batch.recK_typed_at_end",
            "VLean.K.History.Batch.recData_supplied",
            "VLean.K.History.Batch.recK_supplied",
            "VLean.K.History.Batch.producerChecks",
            "VLean.K.History.Batch.recData_producer",
            "VLean.K.History.Batch.recK_producer",
            "VLean.K.History.Batch.recData_block",
            "VLean.K.History.Batch.recK_block",
            "VLean.K.History.Batch.recData_installed",
            "VLean.K.History.Batch.recK_installed",
        ],
        "Proof.K.Family.RecData.Headers": [
            "VLean.K.Family.RecData.RecInfo.header",
            "VLean.K.Family.RecData.RecHeader.unique",
            "VLean.K.Family.RecData.header_of_source",
        ],
        "Proof.K.Family.RecData.Imports": [
            "VLean.K.Family.RecData.RecInfo.unique",
            "VLean.K.Family.RecData.importedRow_of_source",
            "VLean.K.Family.RecData.supplied_of_recData",
            "VLean.K.Family.RecData.supplied_of_recK",
        ],
        "Proof.K.Family.RecData.Installed": [
            "VLean.K.Family.RecData.recData_of_records",
            "VLean.K.Family.RecData.recK_of_records",
        ],
        "Proof.K.Family.RecData.Inventory": [
            "VLean.K.Family.RecData.Provider.mem_all",
            "VLean.K.Family.RecData.dataColumns",
            "VLean.K.Family.RecData.Provider.KColumns.isK",
            "VLean.K.Family.RecData.kColumns",
        ],
        "Proof.K.Family.RecData.Producer": [
            "VLean.K.Family.RecData.producer_of_header",
        ],
        "Proof.K.Family.RecData.Published": [
            "VLean.K.Family.RecData.BlockRecord.recData",
            "VLean.K.Family.RecData.BlockK.recK",
            "VLean.K.Family.RecData.NestedRecord.recData",
            "VLean.K.Family.RecData.Checks.of_check",
            "VLean.K.Family.RecData.dataBlock_of_source",
            "VLean.K.Family.RecData.kBlock_of_source",
            "VLean.K.Family.RecData.dataBlock_of_recData",
            "VLean.K.Family.RecData.kBlock_of_recK",
            "VLean.K.Family.RecData.DataBlock.rank_bounds",
            "VLean.K.Family.RecData.KBlock.rank_bounds",
            "VLean.K.Family.RecData.recData_at",
            "VLean.K.Family.RecData.recK_at",
        ],
        "Proof.K.Family.RecData.Request": [
            "VLean.K.Family.RecData.Source.member",
            "VLean.K.Family.RecData.Provider.direct_route",
            "VLean.K.Family.RecData.Provider.route_columns",
            "VLean.K.Family.RecData.Provider.route_listed",
            "VLean.K.Family.RecData.Source.active",
            "VLean.K.Family.RecData.Source.record",
            "VLean.K.Family.RecData.Source.slot",
            "VLean.K.Family.RecData.source_of_data_message",
            "VLean.K.Family.RecData.slot_of_message",
            "VLean.K.Family.RecData.source_of_recData",
            "VLean.K.Family.RecData.source_of_recK",
            "VLean.K.Family.RecData.data_fields",
            "VLean.K.Family.RecData.k_fields",
            "VLean.K.Family.RecData.slot_of_recData",
            "VLean.K.Family.RecData.slot_of_recK",
            "VLean.K.Family.RecData.recData_slot_agrees",
            "VLean.K.Family.RecData.recK_slot_agrees",
            "VLean.K.Family.RecData.recK_rank",
            "VLean.K.Family.RecData.dataRow_of_recData",
            "VLean.K.Family.RecData.kRow_of_recK",
        ],
        "Proof.K.Nested.Formation.SourceGroup.Groups": [
            "VLean.K.Nested.Formation.SourceGroup.bound_eq",
            "VLean.K.Nested.Formation.SourceGroup.absorb_unique",
            "VLean.K.Nested.Formation.SourceGroup.MemberAddress.eq",
            "VLean.K.Nested.Formation.SourceGroup.MemberAddress.unique",
            "VLean.K.Nested.Formation.SourceGroup.Rooted.dims",
            "VLean.K.Nested.Formation.SourceGroup.Rooted.former_eq",
            "VLean.K.Nested.Formation.SourceGroup.Rooted.root_eq",
            "VLean.K.Nested.Formation.SourceGroup.groupAt_dims",
            "VLean.K.Nested.Formation.SourceGroup.groupAt_member",
        ],
        "Proof.K.Nested.Formation.SourceGroup.History": [
            "VLean.K.History.Batch.groupsAt_of_rooted",
            "VLean.K.History.Batch.groupsAt_of_prior",
        ],
        "Proof.K.Nested.Formation.SourceGroup.Prefix": [
            "VLean.K.Nested.Formation.SourceGroup.pred_val",
            "VLean.K.Nested.Formation.SourceGroup.absorb_snoc",
            "VLean.K.Nested.Formation.SourceGroup.row_of_request",
            "VLean.K.Nested.Formation.SourceGroup.prefix_of_request",
        ],
        "Proof.K.Nested.Formation.SourceGroup.Reads": [
            "VLean.K.Nested.Formation.SourceGroup.reads_of_rooted",
            "VLean.K.Nested.Formation.SourceGroup.blockMembers_of_rooted",
            "VLean.K.Nested.Formation.SourceGroup.family_of_request",
        ],
        "Proof.K.Nested.Formation.SourceGroup.Root": [
            "VLean.K.Nested.Formation.SourceGroup.header_eq",
            "VLean.K.Nested.Formation.SourceGroup.completed_of_request",
            "VLean.K.Nested.Formation.SourceGroup.completed_agrees",
            "VLean.K.Nested.Formation.SourceGroup.completed_unique",
            "VLean.K.Nested.Formation.SourceGroup.completed_agrees_published",
        ],
        "Proof.K.Nested.Formation.SourceGroup.Row": [
            "VLean.K.Nested.Formation.SourceGroup.blockType_opens",
            "VLean.K.Nested.Formation.SourceGroup.blockType_opens_of_replay",
        ],
        "Proof.K.Nested.Formation.SourceGroup.Join": [
            "VLean.K.Nested.Formation.SourceGroup.MemberAddress.slot_iff",
            "VLean.K.Nested.Formation.SourceGroup.Join.member_iff",
            "VLean.K.Nested.Formation.SourceGroup.Join.answers_iff",
            "VLean.K.Nested.Formation.SourceGroup.Join.compatible_of_bound",
        ],
        "Proof.K.Nested.Formation.SourceGroup.Witness": [
            "VLean.K.Nested.Formation.SourceGroup.Witness.model_good",
            "VLean.K.Nested.Formation.SourceGroup.Witness.model_functional",
            "VLean.K.Nested.Formation.SourceGroup.Witness.slot_injective",
            "VLean.K.Nested.Formation.SourceGroup.Witness.opens",
            "VLean.K.Nested.Formation.SourceGroup.Witness.first_rooted",
            "VLean.K.Nested.Formation.SourceGroup.Witness.second_rooted",
            "VLean.K.Nested.Formation.SourceGroup.Witness.first_address",
            "VLean.K.Nested.Formation.SourceGroup.Witness.second_address",
            "VLean.K.Nested.Formation.SourceGroup.Witness.hypotheses_satisfiable",
            "VLean.K.Nested.Formation.SourceGroup.Witness.first_bound",
            "VLean.K.Nested.Formation.SourceGroup.Witness.second_bound",
            "VLean.K.Nested.Formation.SourceGroup.Witness.families",
            "VLean.K.Nested.Formation.SourceGroup.Witness.homed",
            "VLean.K.Nested.Formation.SourceGroup.Witness.addresses",
            "VLean.K.Nested.Formation.SourceGroup.Witness.structural_insufficient",
        ],
        "Proof.K.Nested.Publication.Determinism": [
            "VLean.K.Nested.Publication.Commits.same",
            "VLean.K.Nested.Publication.MemberOpens.same",
            "VLean.K.Nested.Publication.RootOpens.same",
        ],
        "Proof.K.History.Evidence": [
            "VLean.K.History.Evidence.empty",
            "VLean.K.History.Evidence.point",
            "VLean.K.History.Evidence.quotient",
            "VLean.K.History.Evidence.add_family",
            "VLean.K.History.Evidence.add_nested",
            "VLean.K.History.Evidence.origin",
            "VLean.K.History.Evidence.paired",
            "VLean.K.History.Evidence.rooted",
        ],
        "Proof.K.History.Evidence.Counts": [
            "VLean.K.History.Admitted.groupedAt",
            "VLean.K.History.CountAt.unique",
            "VLean.K.History.CountAt.tag",
            "VLean.K.History.Evidence.declared",
            "VLean.K.History.Batch.member_kind",
            "VLean.K.History.Batch.member_count",
            "VLean.K.History.Batch.observed_of_evidence",
        ],
        "Proof.K.History.Evidence.Retention": [
            "VLean.K.History.Admitted.rules",
            "VLean.K.History.Admitted.placements",
            "VLean.K.History.Admitted.fields",
            "VLean.K.History.Fields.empty",
            "VLean.K.History.Fields.point",
            "VLean.K.History.Fields.quotient",
            "VLean.K.History.Fields.add_family",
            "VLean.K.History.Fields.add_nested",
            "VLean.K.History.Fields.transport",
            "VLean.K.History.Evidence.transport",
            "VLean.K.History.assign_with_evidence",
            "VLean.K.History.Admitted.evidence",
            "VLean.K.History.Retains.start",
            "VLean.K.History.Batch.quotient_conditions",
            "VLean.K.History.Batch.authorizes",
        ],
        "Proof.K.History.Evidence.Staged": [
            "VLean.K.History.EvidenceChecks.root",
            "VLean.K.History.Batch.staged_rooted",
            "VLean.K.History.Batch.staged_pairs",
            "VLean.K.History.Batch.staged_counts",
            "VLean.K.History.Batch.staged_evidence",
        ],
        "Proof.K.History.Evidence.Nested": [
            "VLean.K.History.Batch.count_of_publication",
            "VLean.K.History.Batch.entry_columns",
            "VLean.K.History.Batch.nested_published",
            "VLean.K.History.Batch.nested_count",
            "VLean.K.History.Batch.nested_bound_root",
            "VLean.K.History.Batch.nested_member",
            "VLean.K.History.Batch.nested_ctor",
            "VLean.K.History.Batch.nested_rooted",
            "VLean.K.History.Batch.nested_pairs",
            "VLean.K.History.Batch.nested_evidence",
        ],
        "Proof.K.History.Evidence.Direct.Loop": [
            "VLean.K.History.Direct.checkBus_joint",
            "VLean.K.History.Direct.active_left",
            "VLean.K.History.Direct.active_right",
            "VLean.K.History.Direct.loop_joint",
            "VLean.K.History.Direct.rows_of_request",
        ],
        "Proof.K.History.Evidence.Direct.Pair": [
            "VLean.K.History.Direct.pair_of_row",
            "VLean.K.History.Direct.root_of_row",
        ],
        "Proof.K.History.Evidence.Direct": [
            "VLean.K.History.Direct.rooted_of_opening",
            "VLean.K.History.Direct.evidence_named",
            "VLean.K.History.Direct.count_of_record",
            "VLean.K.History.Direct.empty_evidence",
            "VLean.K.History.Direct.direct_evidence",
            "VLean.K.History.Direct.Decoded.evidence",
        ],
        "Proof.K.Family.DataFields.Inventory": [
            "VLean.K.Family.DataFields.local_routes",
            "VLean.K.Family.DataFields.import_routes",
            "VLean.K.Family.DataFields.planned_places",
        ],
        "Proof.K.Family.DataFields.Header": [
            "VLean.K.Family.DataFields.Opens.eq",
            "VLean.K.Family.DataFields.kind_opens",
            "VLean.K.Family.DataFields.member_header",
            "VLean.K.Family.DataFields.place_header",
            "VLean.K.Family.DataFields.route_header",
        ],
        "Proof.K.Family.DataFields.Import": [
            "VLean.K.Family.DataFields.export_header",
            "VLean.K.Family.DataFields.header_total",
            "VLean.K.Family.DataFields.plan_opens",
            "VLean.K.Family.DataFields.import_header",
        ],
        "Proof.K.Family.DataFields": [
            "VLean.K.Family.DataFields.Describes.eq",
            "VLean.K.Family.DataFields.local_describes",
            "VLean.K.Family.DataFields.source_describes",
            "VLean.K.Family.DataFields.describes_of_message",
            "VLean.K.Family.DataFields.indData_fields",
            "VLean.K.Family.DataFields.ctorData_fields",
            "VLean.K.History.Batch.indData_agree",
            "VLean.K.History.Batch.ctorData_agree",
        ],
        "Proof.K.Family.RecFields.Inventory": [
            "VLean.K.Family.RecFields.place_of_provider",
            "VLean.K.Family.RecFields.route_of_place",
        ],
        "Proof.K.Family.RecFields.Members": [
            "VLean.K.Family.RecFields.row_origin",
            "VLean.K.Family.RecFields.tied_of_active",
            "VLean.K.Family.RecFields.place_read",
            "VLean.K.Family.RecFields.place_shown",
            "VLean.K.Family.RecFields.place_coords",
            "VLean.K.Family.RecFields.item_of_kind",
            "VLean.K.Family.RecFields.rules_reach",
            "VLean.K.Family.RecFields.header_reach",
            "VLean.K.Family.RecFields.place_of_recursor",
            "VLean.K.Family.RecFields.recursor_of_place",
            "VLean.K.Family.RecFields.place_exposes",
        ],
        "Proof.K.Family.RecFields.Local": [
            "VLean.K.Family.RecFields.Small.prefix_val",
            "VLean.K.Family.RecFields.small_of_source",
            "VLean.K.Family.RecFields.exposed_of_source",
            "VLean.K.Family.RecFields.exposed_of_row",
        ],
        "Proof.K.Family.RecFields": [
            "VLean.K.Family.RecFields.Checks.members",
            "VLean.K.Family.RecFields.Checks.bounds",
            "VLean.K.Family.RecFields.Checks.producer",
            "VLean.K.Family.RecFields.Exposed.declares",
            "VLean.K.Family.RecFields.Declares.unique",
            "VLean.K.History.Batch.declaration_exposed",
            "VLean.K.History.Batch.source_declares",
            "VLean.K.History.Batch.recData_exposes",
            "VLean.K.History.Batch.recK_exposes",
            "VLean.K.History.Batch.recData_agrees",
            "VLean.K.History.Batch.recK_agrees",
        ],
        "Proof.K.Family.RuleFields.Chain": [
            "VLean.K.Family.RuleFields.ports_checked",
            "VLean.K.Family.RuleFields.reader_rules",
            "VLean.K.Family.RuleFields.rules_reader",
            "VLean.K.Family.RuleFields.reader_reference",
            "VLean.K.Family.RuleFields.reader_relative",
            "VLean.K.Family.RuleFields.state_opens",
            "VLean.K.Family.RuleFields.state_reaches",
            "VLean.K.Family.RuleFields.rule_in_interface",
        ],
        "Proof.K.Family.RuleFields.Address": [
            "VLean.K.Family.RuleFields.published_of_request",
            "VLean.K.Family.RuleFields.interface_in_root",
            "VLean.K.Family.RuleFields.Published.address",
            "VLean.K.Family.RuleFields.Published.opens",
            "VLean.K.Family.RuleFields.root_read",
            "VLean.K.Family.RuleFields.kind_exposes",
        ],
        "Proof.K.Family.RuleFields.Local": [
            "VLean.K.Family.RuleFields.givers_plans",
            "VLean.K.Family.RuleFields.giver_active",
            "VLean.K.Family.RuleFields.giver_gives",
            "VLean.K.Family.RuleFields.giver_block",
            "VLean.K.Family.RuleFields.plan_operands",
        ],
        "Proof.K.Family.RuleFields": [
            "VLean.K.Family.RuleFields.Exposed.unique",
            "VLean.K.Family.RuleFields.local_reference_unique",
            "VLean.K.Family.RuleFields.row_rule",
            "VLean.K.Family.RuleFields.local_rule",
            "VLean.K.Family.RuleFields.item_rule",
            "VLean.K.Family.RuleFields.digest_not_exposed",
        ],
        "Proof.K.Family.Relative.Reads": [
            "VLean.K.Family.Relative.Reads.mono",
            "VLean.K.Family.Relative.Reads.unique",
        ],
        "Proof.K.Family.Relative.Rows": [
            "VLean.K.Family.Relative.reference_row",
            "VLean.K.Family.Relative.form_of_request",
        ],
        "Proof.K.Family.Relative.Term": [
            "VLean.K.Family.Relative.leaf_reads",
            "VLean.K.Family.Relative.reads_of_request",
        ],
        "Proof.K.Family.Relative.Roots": [
            "VLean.K.Family.Relative.bound_of_request",
            "VLean.K.Family.Relative.Bound.eq",
            "VLean.K.Family.Relative.Root.interfaces",
            "VLean.K.Family.Relative.reference_cases",
            "VLean.K.Family.Relative.Bound.address_eq",
        ],
        "Proof.K.Family.Relative": [
            "VLean.K.Family.Relative.term_reads",
            "VLean.K.Family.Relative.address_not_local",
            "VLean.K.Family.Relative.reference_unique",
            "VLean.K.Family.Relative.term_unique",
            "VLean.K.Family.Relative.rule_unique",
            "VLean.K.Family.Relative.recursor_bound",
            "VLean.K.Family.Relative.common_root",
        ],
        "Proof.K.History.Evidence.StagedFields.Columns": [
            "VLean.K.History.StagedFields.array_length",
            "VLean.K.History.StagedFields.recursive_flag",
            "VLean.K.History.StagedFields.constructors_length",
            "VLean.K.History.StagedFields.member_columns",
            "VLean.K.History.StagedFields.ctor_params",
        ],
        "Proof.K.History.Evidence.StagedFields": [
            "VLean.K.History.Batch.staged_fields",
        ],
        "Proof.K.History.Evidence.DirectFields.Loop": [
            "VLean.K.History.Direct.active_of_place",
            "VLean.K.History.Direct.Mold.unique",
            "VLean.K.History.Direct.mold_of_form",
            "VLean.K.History.Direct.foldr_pi",
            "VLean.K.History.Direct.loop_rows",
            "VLean.K.History.Direct.items_agree",
        ],
        "Proof.K.History.Evidence.DirectFields.Recursor": [
            "VLean.K.History.Batch.declared_header",
        ],
        "Proof.K.History.Evidence.DirectFields.Header": [
            "VLean.K.History.Direct.head_row",
        ],
        "Proof.K.History.Evidence.DirectFields": [
            "VLean.K.History.Direct.fields_named",
            "VLean.K.History.Direct.empty_fields",
            "VLean.K.History.Direct.direct_fields",
            "VLean.K.History.Direct.Decoded.fields",
        ],
        "Proof.K.History.Evidence.NestedFields.Rows": [
            "VLean.K.History.NestedFields.placed_of_request",
            "VLean.K.History.NestedFields.outer_placed",
            "VLean.K.History.NestedFields.inner_placed",
            "VLean.K.History.NestedFields.recursor_placed",
            "VLean.K.History.NestedFields.member_placed",
            "VLean.K.History.NestedFields.ctor_placed",
        ],
        "Proof.K.History.Evidence.NestedFields.Flag": [
            "VLean.K.History.NestedFields.scan_bit",
            "VLean.K.History.NestedFields.flag_bit",
        ],
        "Proof.K.History.Evidence.NestedFields": [
            "VLean.K.History.Batch.nested_former_column",
            "VLean.K.History.Batch.nested_ctor_at",
            "VLean.K.History.Batch.nested_recursor_at",
            "VLean.K.History.Batch.nested_fields",
        ],
        "Proof.K.History.Evidence.Columns": [
            "VLean.K.History.Admitted.column",
            "VLean.K.History.Batch.column",
            "VLean.K.History.Fields.memberFields",
            "VLean.K.History.RecursorAt.header",
        ],
        "Proof.K.History.Evidence.Read": [
            "VLean.K.History.ctor_at_rank",
            "VLean.K.History.Batch.indData_of_history",
            "VLean.K.History.Batch.ctorData_of_history",
            "VLean.K.History.Batch.recData_of_history",
            "VLean.K.History.Batch.recK_of_history",
        ],
        "Proof.K.History.Evidence.Owner": [
            "VLean.K.History.ordinal_of_pair",
            "VLean.K.History.Batch.ctorOf_of_history",
        ],
        "Proof.K.History.Evidence.RuleCount": [
            "VLean.K.History.Batch.countsRules",
        ],
        "Proof.K.Family.Common.Inventory": [
            "VLean.K.Family.Common.port_eq",
        ],
        "Proof.K.Family.Common.Admission": [
            "VLean.K.Family.Common.Admits.emits",
            "VLean.K.Family.Common.admission_single",
            "VLean.K.Family.Common.admission_unique",
            "VLean.K.Family.Common.Admits.root_eq",
            "VLean.K.Family.Common.admits_direct",
            "VLean.K.Family.Common.admits_seal",
            "VLean.K.Family.Common.certificate_of_header",
            "VLean.K.Family.Common.admits_nested",
        ],
        "Proof.K.Family.Common.Places": [
            "VLean.K.Family.Common.place_of_request",
            "VLean.K.Family.Common.admits_member",
            "VLean.K.Family.Common.admits_ctor",
            "VLean.K.Family.Common.admits_child",
            "VLean.K.Family.Common.admits_read",
            "VLean.K.Family.Common.admits_place",
        ],
        "Proof.K.Family.Common": [
            "VLean.K.Family.Common.Checks.interface",
            "VLean.K.Family.Common.Checks.header",
            "VLean.K.Family.Common.root_of_bound",
            "VLean.K.Family.Common.common_self",
            "VLean.K.Family.Common.common",
            "VLean.K.Family.Common.term_unique",
            "VLean.K.Family.Common.rule_unique",
            "VLean.K.Family.Common.exposed_of_provided",
            "VLean.K.Family.Common.interface_rule_unique",
        ],
        "Proof.K.History.Evidence.RuleImport.Rows": [
            "VLean.K.History.RuleImport.plan_checked",
            "VLean.K.History.RuleImport.empty_checked",
            "VLean.K.History.RuleImport.RuleRow.localItem",
            "VLean.K.History.RuleImport.walk",
            "VLean.K.History.RuleImport.ruled_of_head",
            "VLean.K.History.RuleImport.Ruled.mono",
        ],
        "Proof.K.History.Evidence.RuleImport.Chains": [
            "VLean.K.History.RuleImport.family_ruled",
            "VLean.K.History.RuleImport.direct_ruled",
            "VLean.K.History.RuleImport.nested_ruled",
        ],
        "Proof.K.History.Evidence.RuleImport": [
            "VLean.K.History.RuleImport.ruled_of_provider",
            "VLean.K.History.RuleImport.local_of_imported",
        ],
        "Proof.K.History.Evidence.OwnerParent.Count": [
            "VLean.K.History.IndAt.count_unique",
            "VLean.K.History.IndAt.count_lt",
            "VLean.K.History.ctor_of_pairs",
            "VLean.K.History.role_of_pair",
            "VLean.K.History.counted_of_entry",
            "VLean.K.History.ctorOf_of_counted",
        ],
        "Proof.K.History.Evidence.OwnerParent.Local": [
            "VLean.K.History.entry_of_type",
            "VLean.K.History.entry_of_family",
            "VLean.K.History.entry_of_nested",
            "VLean.K.History.Batch.counted_of_local",
        ],
        "Proof.K.History.Evidence.OwnerParent": [
            "VLean.K.History.Batch.slot_rank",
            "VLean.K.History.Batch.import_typed",
            "VLean.K.History.Batch.ctorOf_of_parent",
        ],
        "Proof.K.History.Evidence.RuleRead": [
            "VLean.K.History.Batch.rule_contribution",
            "VLean.K.History.Admitted.recursor_of_bound",
            "VLean.K.History.RuleCount.lt",
            "VLean.K.History.RuleTable.read",
        ],
        "Proof.K.History.Evidence.RuleHistory": [
            "VLean.K.History.RuleHistory.add",
            "VLean.K.History.RuleHistory.transport",
            "VLean.K.History.RecursorAt.table",
            "VLean.K.History.HasRules.published",
            "VLean.K.History.Batch.rule_of_history",
        ],
        "Proof.K.History.Evidence.RuleLocal": [
            "VLean.K.History.Batch.rule_of_plan",
            "VLean.K.History.Batch.local_item",
        ],
        "Proof.K.History.Evidence.Producers": [
            "VLean.K.History.HasProducer.produced",
            "VLean.K.History.produced_of_backed",
            "VLean.K.History.preservesProducer",
            "VLean.K.History.Batch.hasProducer",
            "VLean.K.History.Batch.imported_item",
        ],
        "Proof.K.History.Evidence.StagedRules": [
            "VLean.K.History.Batch.staged_rule_count",
            "VLean.K.History.Batch.staged_rule_given",
            "VLean.K.History.Batch.sealed_rules",
            "VLean.K.History.Batch.staged_rules",
        ],
        "Proof.K.History.Evidence.DirectRules.Loop": [
            "VLean.K.History.Direct.rule_rows",
            "VLean.K.History.Direct.gives_of_whole",
        ],
        "Proof.K.History.Evidence.DirectRules": [
            "VLean.K.History.Direct.rules_named",
            "VLean.K.History.Direct.empty_rules",
            "VLean.K.History.Direct.direct_rules",
            "VLean.K.History.Direct.Decoded.rules",
        ],
        "Proof.K.History.Evidence.NestedRules.Rows": [
            "VLean.K.History.NestedFields.rule_placed",
        ],
        "Proof.K.History.Evidence.NestedRules": [
            "VLean.K.History.Batch.nested_rule_count",
            "VLean.K.History.Batch.nested_rule_given",
            "VLean.K.History.Batch.nested_rules",
        ],
        "Proof.K.History.Reuse.Ordinary": [
            "VLean.K.History.Reuse.Links.of_slots",
            "VLean.K.History.Reuse.Slots.of_entries",
            "VLean.K.History.Reuse.staged_links",
            "VLean.K.History.Reuse.staged_slots",
            "VLean.K.History.Reuse.staged_reuse",
            "VLean.K.History.Reuse.Slots.named",
            "VLean.K.History.Reuse.direct_rank",
            "VLean.K.History.Reuse.direct_slots",
            "VLean.K.History.Reuse.direct_links",
            "VLean.K.History.Reuse.direct_reuse",
        ],
        "Proof.K.History.Reuse.Nested.Links": [
            "VLean.K.History.Batch.nested_reuse_links",
        ],
        "Proof.K.History.Reuse.Nested.Slots": [
            "VLean.K.History.Batch.nested_rank_ne",
            "VLean.K.History.Batch.nested_stored",
            "VLean.K.History.Batch.nested_reuse_slots",
        ],
        "Proof.K.History.Reuse.Nested": [
            "VLean.K.History.Batch.nested_reuse",
        ],
        "Proof.K.History.Reuse.Overlap.Owner": [
            "VLean.K.History.Reuse.Owns.former_unique",
            "VLean.K.History.Reuse.mem_constants",
            "VLean.K.History.Reuse.Shape.isFormer",
            "VLean.K.History.Reuse.Shape.owner",
            "VLean.K.History.Reuse.Shape.common_former",
        ],
        "Proof.K.History.Reuse.Overlap.Members": [
            "VLean.K.History.Reuse.pair_child_unique",
            "VLean.K.History.Reuse.ctor_count_unique",
            "VLean.K.History.Reuse.Shape.same_members",
            "VLean.K.History.Reuse.SameMembers.get",
        ],
        "Proof.K.History.Reuse.Overlap.Auxiliary": [
            "VLean.K.History.Reuse.ruleCount_unique",
            "VLean.K.History.Reuse.prefix_unique",
            "VLean.K.History.Reuse.length_eq_of_total",
            "VLean.K.History.Reuse.original_mem",
            "VLean.K.History.Reuse.Shape.auxiliary_address",
            "VLean.K.History.Reuse.Shape.recursor_address",
            "VLean.K.History.Reuse.Shape.auxiliary_length",
        ],
        "Proof.K.History.Reuse.Overlap": [
            "VLean.K.History.Reuse.Stored.addressed",
            "VLean.K.History.Reuse.Slots.addressed",
            "VLean.K.History.Reuse.Shape.overlap_address",
            "VLean.K.History.Reuse.Shape.overlap_of_addressed",
        ],
        "Proof.K.Family.MemberType.Rows": [
            "VLean.K.Family.MemberType.Typed.snoc",
            "VLean.K.Family.MemberType.HasType.eq",
            "VLean.K.Family.MemberType.kind_type",
            "VLean.K.Family.MemberType.kind_asks",
            "VLean.K.Family.MemberType.kind_typed",
            "VLean.K.Family.MemberType.rules_typed",
            "VLean.K.Family.MemberType.kind_output_typed",
        ],
        "Proof.K.Family.MemberType.Local": [
            "VLean.K.Family.MemberType.row_of_route",
            "VLean.K.Family.MemberType.type_of_slot",
        ],
        "Proof.K.Family.MemberType": [
            "VLean.K.Family.MemberType.type_unique",
            "VLean.K.Family.MemberType.member_unique",
            "VLean.K.History.Batch.member_type",
        ],
        "Proof.K.History.Reuse.Shapes": [
            "VLean.K.History.Reuse.Shape.ordinary",
            "VLean.K.History.Reuse.Shape.nested",
            "VLean.K.History.Reuse.Placements.add",
            "VLean.K.History.Reuse.Placed.transport",
            "VLean.K.History.Reuse.Placements.transport",
        ],
        "Proof.K.History.Reuse.Declared": [
            "VLean.K.History.Reuse.Slots.from_declaration",
            "VLean.K.History.Reuse.Slots.declares",
        ],
        "Proof.K.History.Reuse.Fresh": [
            "VLean.K.History.Reuse.Stored.unique",
            "VLean.K.History.Reuse.Stored.count",
            "VLean.K.History.Reuse.Placements.at_index",
            "VLean.K.History.Reuse.Placed.covered",
            "VLean.K.History.Reuse.Placed.fresh_or_covered",
        ],
        "Proof.K.Judgment.Normal.Ranked": [
            "VLean.K.Judgment.EarlierCtor.mono",
            "VLean.K.Judgment.EarlierRec.mono",
            "VLean.K.Judgment.Normal.RankedRecData.mono",
        ],
        "Proof.K.Judgment.Stuck.Ranked": [
            "VLean.K.Judgment.Stuck.RankedDeclarations.mono",
        ],
        "Proof.K.Judgment.Iota.Ranked": [
            "VLean.K.Judgment.Iota.RankedRules.mono",
        ],
        "Proof.K.Judgment.AtCut": [
            "VLean.K.Judgment.declaration_rank",
            "VLean.K.Judgment.Stuck.ReadsDeclarations.atCut",
            "VLean.K.Judgment.Iota.ReadsRules.atCut",
        ],
        "Proof.K.Judgment.Iota.Shared": [
            "VLean.K.Judgment.Iota.Reads.mono",
            "VLean.K.Judgment.Iota.Cols.spine_mem",
            "VLean.K.Judgment.Iota.Cols.constructor_mem",
            "VLean.K.Judgment.Iota.Cols.firing_mem",
            "VLean.K.Judgment.Iota.Cols.extra_mem",
            "VLean.K.Judgment.Iota.Cols.exact_mem",
            "VLean.K.Judgment.Iota.Cols.inst_mem",
            "VLean.K.Judgment.Iota.digestCols_total",
            "VLean.K.Judgment.Iota.raw_total",
            "VLean.K.Judgment.Iota.Cols.recData",
            "VLean.K.Judgment.Iota.Cols.ctorData",
            "VLean.K.Judgment.Iota.Cols.earlierCtor",
            "VLean.K.Judgment.Iota.Cols.recursorPrefix",
            "VLean.K.Judgment.Iota.Cols.public",
            "VLean.K.Judgment.Iota.Cols.ctorSpine",
            "VLean.K.Judgment.Iota.Cols.recursorType",
            "VLean.K.Judgment.Iota.Cols.fire",
            "VLean.K.Judgment.Iota.Cols.facts",
        ],
        "Proof.K.Judgment.Projection.Stores": [
            "VLean.K.Judgment.Projection.Lookups.mono",
            "VLean.K.Judgment.Projection.slotRow",
            "VLean.K.Judgment.Projection.slot_unique",
            "VLean.K.Judgment.Projection.request",
            "VLean.K.Judgment.Projection.subject",
            "VLean.K.Judgment.Projection.head",
            "VLean.K.Judgment.Projection.arrayLength",
            "VLean.K.Judgment.Projection.levelCount",
            "VLean.K.Judgment.Projection.fieldBound",
            "VLean.K.Judgment.Projection.child_lt",
            "VLean.K.Judgment.Projection.below",
        ],
        "Proof.K.History.Locality.Family": [
            "VLean.K.History.Locality.familyStep",
            "VLean.K.History.Locality.familyStep_of_kept",
        ],
        "Proof.K.History.Locality.Family.Example": [
            "VLean.K.History.Locality.FamilyExample.sliceOfBase",
            "VLean.K.History.Locality.FamilyExample.baseTransfer",
            "VLean.K.History.Locality.FamilyExample.trueStep",
            "VLean.K.History.Locality.FamilyExample.mutualStep",
        ],
        "Proof.K.History.Stage.Context": [
            "VLean.K.History.Stage.receives",
            "VLean.K.History.Stage.agree",
            "VLean.K.History.Stage.closed",
        ],
        "Proof.K.History.Stage.Ranked": [
            "VLean.K.History.Batch.ranked_at_finish",
        ],
        "Proof.K.History.Stage.Replay": [
            "VLean.K.History.Stage.replay",
        ],
        "Proof.K.History.Stage.Columns": [
            "VLean.K.History.Stage.agrees",
            "VLean.K.History.Stage.slot_type",
            "VLean.K.History.Stage.eager",
            "VLean.K.History.Stage.columns",
        ],
        "Proof.K.History.Stage.Judgments": [
            "VLean.K.History.Stage.below_masked",
            "VLean.K.History.Stage.Columns.declarations",
            "VLean.K.History.Stage.Columns.rules",
            "VLean.K.History.Stage.below",
        ],
        "Proof.K.History.Stage.Family": [
            "VLean.K.History.Batch.masked_stages_of_span",
            "VLean.K.History.Batch.MaskedStages.seal",
            "VLean.K.History.Batch.MaskedStages.singleton",
            "VLean.K.History.Batch.stages_of_span",
            "VLean.K.History.Batch.Stages.seal",
            "VLean.K.History.Batch.Stages.singleton",
        ],
        "Proof.K.History.Stage.Pins": [
            "VLean.K.History.Stage.natOpClass",
            "VLean.K.History.Stage.slotPins",
            "VLean.K.History.Stage.literalPins",
            "VLean.K.History.Stage.quotientPins",
            "VLean.K.History.Stage.arithmeticPins",
        ],
        "Proof.K.History.Stage.Pins.Entries": [
            "VLean.K.History.Stage.recursor_unprotected",
            "VLean.K.History.Stage.entry_excluded",
            "VLean.K.History.Stage.entry_pins",
            "VLean.K.History.Stage.entry_class",
        ],
        "Proof.K.History.Stage.DirectTypes.Root": [
            "VLean.K.History.Reuse.UnderRoot.eq",
            "VLean.K.History.Reuse.Owns.under",
            "VLean.K.History.Reuse.Shape.shared_of_under",
        ],
        "Proof.K.History.Stage.DirectTypes.Rank": [
            "VLean.K.History.Stage.Ends.eq",
            "VLean.K.History.Stage.ends_of_published",
            "VLean.K.History.Stage.bound_of_slot",
        ],
        "Proof.K.History.Stage.DirectTypes.Package": [
            "VLean.K.History.Stage.direct_placed",
            "VLean.K.History.Stage.package_placed",
        ],
        "Proof.K.History.Stage.DirectTypes": [
            "VLean.K.History.Stage.direct_span",
            "VLean.K.History.Stage.direct_former",
            "VLean.K.History.Stage.last_of_available",
            "VLean.K.History.Stage.entry_of_rank",
            "VLean.K.History.Stage.direct_local_types",
        ],
        "Proof.K.History.Stage.SealTypes.Rows": [
            "VLean.K.History.Stage.SealTypes.span_of_seal",
            "VLean.K.History.Stage.SealTypes.not_single",
            "VLean.K.History.Stage.SealTypes.not_direct",
            "VLean.K.History.Stage.SealTypes.not_child",
            "VLean.K.History.Stage.SealTypes.not_nested",
            "VLean.K.History.Stage.SealTypes.slot_of_declared",
            "VLean.K.History.Stage.SealTypes.ready_of_provisional",
        ],
        "Proof.K.History.Stage.SealTypes": [
            "VLean.K.History.Batch.PackageChecks.sealTypes",
            "VLean.K.History.Stage.SealTypes.former_of_slot",
            "VLean.K.History.Batch.seal_span",
            "VLean.K.History.Batch.seal_slot",
            "VLean.K.History.Batch.formers_available",
            "VLean.K.History.Batch.entries_available",
        ],
        "Proof.K.History.Stage.Admissions": [
            "VLean.K.History.Batch.direct_judgments_masked",
            "VLean.K.History.Batch.staged_judgments_masked",
            "VLean.K.History.Batch.staged_facts",
            "VLean.K.History.Batch.staged_judgments",
            "VLean.K.History.Batch.direct_judgments",
            "VLean.K.History.Batch.direct_facts",
        ],
        "Proof.K.History.Stage.Policy": [
            "VLean.K.History.Batch.inputs_of_policy",
        ],
        "Proof.EndToEnd.Readback.Recursors.Unprotected.Interface": [
            "VLean.EndToEnd.Pins.address_single",
        ],
        "Proof.EndToEnd.Readback.Recursors.Unprotected": [
            "VLean.K.History.Batch.nested_entry",
            "VLean.K.History.Batch.nested_auxiliary",
            "VLean.K.History.Batch.nested_not_single",
            "VLean.K.History.Batch.nested_unprotected",
        ],
        "Proof.EndToEnd.Readback.Reserved.Assignment": [
            "VLean.EndToEnd.ReservedNames.initial_cases",
            "VLean.EndToEnd.ReservedNames.initial_injective",
            "VLean.EndToEnd.ReservedNames.wanted",
            "VLean.EndToEnd.ReservedNames.child_name",
            "VLean.EndToEnd.ReservedNames.Requested.ne_sorry",
            "VLean.EndToEnd.ReservedNames.base_ne_sorry",
            "VLean.EndToEnd.ReservedNames.assign",
            "VLean.EndToEnd.ReservedNames.readable_of_setup",
            "VLean.EndToEnd.ReservedNames.assignment_with_permissions",
            "VLean.EndToEnd.ReservedNames.assignment_of_setup",
        ],
        "Proof.EndToEnd.Readback.Reserved.PointRows": [
            "VLean.K.History.Batch.TypedPoint.of_step",
            "VLean.K.History.Batch.typed_point",
        ],
        "Proof.EndToEnd.Readback.Reserved.Routing": [
            "VLean.EndToEnd.Pins.cases_point",
            "VLean.EndToEnd.Pins.point_policy",
        ],
        "Proof.EndToEnd.Readback.Reserved.Address": [
            "VLean.EndToEnd.ReservedNames.read",
            "VLean.EndToEnd.ReservedNames.syntax_missing",
            "VLean.EndToEnd.ReservedNames.syntax_opened",
            "VLean.EndToEnd.ReservedNames.syntax_ordinal",
            "VLean.EndToEnd.ReservedNames.recursor_prefix",
        ],
        "Proof.EndToEnd.Readback.Reserved.Auto": [
            "VLean.EndToEnd.Pins.syntax_witness",
            "VLean.EndToEnd.Pins.autoParam_matches",
            "VLean.EndToEnd.Pins.autoParam_authentic",
        ],
        "Proof.EndToEnd.Readback.Reserved.Auto.Block": [
            "VLean.EndToEnd.Pins.syntax_ind",
            "VLean.EndToEnd.Pins.syntax_not_ctor",
            "VLean.EndToEnd.Pins.syntax_not_rec",
            "VLean.EndToEnd.Pins.syntax_member",
            "VLean.EndToEnd.Pins.syntax_dims",
            "VLean.EndToEnd.Pins.syntax_nested",
            "VLean.EndToEnd.Pins.missing_ctor",
        ],
        "Proof.EndToEnd.Readback.Reserved.Auto.Missing": [
            "VLean.EndToEnd.Pins.missing_stored",
        ],
        "Proof.EndToEnd.Readback.Reserved.Auto.Table": [
            "VLean.EndToEnd.Pins.autoTable_checked",
            "VLean.EndToEnd.Pins.autoParam_label",
            "VLean.EndToEnd.Pins.autoParam_definition",
            "VLean.EndToEnd.Pins.syntax_address",
            "VLean.EndToEnd.Pins.syntax_absorb",
            "VLean.EndToEnd.Pins.syntax_bound",
            "VLean.EndToEnd.Pins.syntax_root",
            "VLean.EndToEnd.Pins.syntax_info",
            "VLean.EndToEnd.Pins.missing_info",
            "VLean.EndToEnd.Pins.recursor_info",
            "VLean.EndToEnd.Pins.missing_type",
            "VLean.EndToEnd.Pins.missing_reference",
            "VLean.EndToEnd.Pins.missing_levels",
            "VLean.EndToEnd.Pins.auto_exposed",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Children": [
            "VLean.EndToEnd.ReservedNames.Catalog.children_of_placed",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Children.Count": [
            "VLean.EndToEnd.ReservedNames.Catalog.Read.constructorCount_eq",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.History": [
            "VLean.EndToEnd.ReservedNames.Catalog.earlier",
            "VLean.EndToEnd.ReservedNames.Catalog.Policy.covered",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Located": [
            "VLean.EndToEnd.ReservedNames.Catalog.locate",
            "VLean.EndToEnd.ReservedNames.Catalog.locate_member",
            "VLean.EndToEnd.ReservedNames.Catalog.locate_point",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Nested": [
            "VLean.EndToEnd.ReservedNames.Catalog.no_nested",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Nested.Auxiliary": [
            "VLean.K.History.Reuse.Shape.first_under",
            "VLean.K.History.Reuse.Links.auxiliary_positive",
            "VLean.K.History.Reuse.Shape.auxiliary_nil",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Nested.Interface": [
            "VLean.EndToEnd.ReservedNames.Catalog.zero_interface",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Node": [
            "VLean.EndToEnd.ReservedNames.Catalog.classify",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Node.Check": [
            "VLean.EndToEnd.ReservedNames.Catalog.Node.pointOk_reads",
            "VLean.EndToEnd.ReservedNames.Catalog.Node.memberOk_under",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Points": [
            "VLean.EndToEnd.ReservedNames.Catalog.Named.all",
            "VLean.EndToEnd.ReservedNames.Catalog.Named.closure_labels",
            "VLean.EndToEnd.ReservedNames.Catalog.dependency_point",
            "VLean.EndToEnd.ReservedNames.Catalog.Policy.point_checks",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Policy": [
            "VLean.EndToEnd.ReservedNames.Catalog.policy_of_setup",
            "VLean.EndToEnd.ReservedNames.Catalog.covered_of_setup",
            "VLean.EndToEnd.ReservedNames.Catalog.point_policy",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Read": [
            "VLean.EndToEnd.ReservedNames.Catalog.read",
            "VLean.EndToEnd.ReservedNames.Catalog.read_child",
            "VLean.EndToEnd.ReservedNames.Catalog.links",
            "VLean.EndToEnd.ReservedNames.Catalog.child_opened",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Read.Check": [
            "VLean.EndToEnd.ReservedNames.Catalog.Read.route_checked",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.inputs_absorbed",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.inputs_blocks",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.word_eq",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.words_eq",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.component_eq",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.nameOk_reads",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.itemsOk_selects",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.memberOk_reads",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.addressOk_reads",
            "VLean.EndToEnd.ReservedNames.Catalog.Read.linkOk_link",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records": [
            "VLean.EndToEnd.ReservedNames.Catalog.described_of_setup",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records.Check": [
            "VLean.EndToEnd.ReservedNames.Catalog.described_premises",
            "VLean.EndToEnd.ReservedNames.Catalog.or_order",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records.Data": [
            "VLean.EndToEnd.ReservedNames.Catalog.dataTable_checked",
            "VLean.EndToEnd.ReservedNames.Catalog.array_family",
            "VLean.EndToEnd.ReservedNames.Catalog.fin_family",
            "VLean.EndToEnd.ReservedNames.Catalog.pUnit_family",
            "VLean.EndToEnd.ReservedNames.Catalog.pProd_family",
            "VLean.EndToEnd.ReservedNames.Catalog.bitVec_family",
            "VLean.EndToEnd.ReservedNames.Catalog.uInt8_family",
            "VLean.EndToEnd.ReservedNames.Catalog.byteArray_family",
            "VLean.EndToEnd.ReservedNames.Catalog.uInt32_family",
            "VLean.EndToEnd.ReservedNames.Catalog.pSigma_family",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records.Decode": [
            "VLean.EndToEnd.ReservedNames.Catalog.Named.label",
            "VLean.EndToEnd.ReservedNames.Catalog.refNode_reads",
            "VLean.EndToEnd.ReservedNames.Catalog.natAt_reads",
            "VLean.EndToEnd.ReservedNames.Catalog.termAt_reads",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records.Family": [
            "VLean.EndToEnd.ReservedNames.Catalog.Entry.spec",
            "VLean.EndToEnd.ReservedNames.Catalog.Family.described",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records.Heterogeneous": [
            "VLean.EndToEnd.ReservedNames.Catalog.heterogeneousTable_checked",
            "VLean.EndToEnd.ReservedNames.Catalog.hPow_family",
            "VLean.EndToEnd.ReservedNames.Catalog.hMod_family",
            "VLean.EndToEnd.ReservedNames.Catalog.hSub_family",
            "VLean.EndToEnd.ReservedNames.Catalog.hAdd_family",
            "VLean.EndToEnd.ReservedNames.Catalog.hDiv_family",
            "VLean.EndToEnd.ReservedNames.Catalog.hMul_family",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records.Homogeneous": [
            "VLean.EndToEnd.ReservedNames.Catalog.homogeneousTable_checked",
            "VLean.EndToEnd.ReservedNames.Catalog.lt_family",
            "VLean.EndToEnd.ReservedNames.Catalog.pow_family",
            "VLean.EndToEnd.ReservedNames.Catalog.natPow_family",
            "VLean.EndToEnd.ReservedNames.Catalog.ofNat_family",
            "VLean.EndToEnd.ReservedNames.Catalog.le_family",
            "VLean.EndToEnd.ReservedNames.Catalog.mod_family",
            "VLean.EndToEnd.ReservedNames.Catalog.sub_family",
            "VLean.EndToEnd.ReservedNames.Catalog.add_family",
            "VLean.EndToEnd.ReservedNames.Catalog.div_family",
            "VLean.EndToEnd.ReservedNames.Catalog.bEq_family",
            "VLean.EndToEnd.ReservedNames.Catalog.mul_family",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Records.Logic": [
            "VLean.EndToEnd.ReservedNames.Catalog.logicTable_checked",
            "VLean.EndToEnd.ReservedNames.Catalog.natLe_family",
            "VLean.EndToEnd.ReservedNames.Catalog.or_family",
            "VLean.EndToEnd.ReservedNames.Catalog.and_family",
            "VLean.EndToEnd.ReservedNames.Catalog.false_family",
            "VLean.EndToEnd.ReservedNames.Catalog.decidable_family",
            "VLean.EndToEnd.ReservedNames.Catalog.hEq_family",
            "VLean.EndToEnd.ReservedNames.Catalog.true_family",
            "VLean.EndToEnd.ReservedNames.Catalog.byteArrayIsValidUTF8_family",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Transfer.Family": [
            "VLean.EndToEnd.ReservedNames.Catalog.Covered.family",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Transfer.Point": [
            "VLean.EndToEnd.ReservedNames.Catalog.Covered.point",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Transfer.Terms": [
            "VLean.EndToEnd.ReservedNames.Catalog.references_of_kept",
            "VLean.EndToEnd.ReservedNames.Catalog.term_congr",
            "VLean.EndToEnd.ReservedNames.Catalog.named_congr",
            "VLean.EndToEnd.ReservedNames.Catalog.type_congr",
            "VLean.EndToEnd.ReservedNames.Catalog.Covered.typed",
        ],
        "Proof.EndToEnd.Readback.Reserved.Matching": [
            "VLean.EndToEnd.ReservedNames.Description.matched",
            "VLean.EndToEnd.ReservedNames.authentic_of_placed",
        ],
        "Proof.EndToEnd.Readback.Reserved.Member": [
            "VLean.EndToEnd.ReservedNames.Ref.refers",
            "VLean.EndToEnd.ReservedNames.MemberSpec.matches",
        ],
        "Proof.EndToEnd.Readback.Reserved.Points": [
            "VLean.EndToEnd.ReservedPoints.point_labels",
            "VLean.EndToEnd.ReservedPoints.swapped_names",
            "VLean.EndToEnd.ReservedPoints.point_mentions",
            "VLean.EndToEnd.ReservedPoints.point_matches",
            "VLean.EndToEnd.ReservedPoints.point_matches_of_history",
            "VLean.EndToEnd.ReservedPoints.quotSound_matches",
            "VLean.EndToEnd.ReservedPoints.point_matches_of_blocks",
        ],
        "Proof.EndToEnd.Readback.Reserved.Points.Check": [
            "VLean.EndToEnd.ReservedPoints.matches_of_check",
        ],
        "Proof.EndToEnd.Readback.Reserved.Points.Closure": [
            "VLean.EndToEnd.ReservedPoints.closure_checked",
            "VLean.EndToEnd.ReservedPoints.dependencies_closed",
        ],
        "Proof.EndToEnd.Readback.Reserved.Points.History": [
            "VLean.EndToEnd.ReservedPoints.Mentions.mono",
            "VLean.EndToEnd.ReservedPoints.Mentions.and",
            "VLean.EndToEnd.ReservedPoints.matches_of_entry",
            "VLean.EndToEnd.ReservedPoints.closure_entry",
            "VLean.EndToEnd.ReservedPoints.Recognized.mentions",
            "VLean.EndToEnd.ReservedPoints.Recognized.nil",
            "VLean.EndToEnd.ReservedPoints.recognized",
            "VLean.EndToEnd.ReservedPoints.closure_matches",
        ],
        "Proof.EndToEnd.Readback.Reserved.Points.Model": [
            "VLean.EndToEnd.ReservedPoints.point_exists",
        ],
        "Proof.EndToEnd.Readback.Reserved.Records": [
            "VLean.EndToEnd.ReservedNames.described_of_setup",
        ],
        "Proof.EndToEnd.Readback.Reserved.Records.Check": [
            "VLean.EndToEnd.ReservedNames.described_premises",
            "VLean.EndToEnd.ReservedNames.bool_order",
        ],
        "Proof.EndToEnd.Readback.Reserved.Records.Decode": [
            "VLean.EndToEnd.ReservedNames.Logged.of_check",
            "VLean.EndToEnd.ReservedNames.scalar_block",
            "VLean.EndToEnd.ReservedNames.scalar_tag",
            "VLean.EndToEnd.ReservedNames.refAt_reads",
            "VLean.EndToEnd.ReservedNames.typeAt_reads",
        ],
        "Proof.EndToEnd.Readback.Reserved.Records.Families": [
            "VLean.EndToEnd.ReservedNames.nat_interfaces",
            "VLean.EndToEnd.ReservedNames.nat_described",
            "VLean.EndToEnd.ReservedNames.bool_interfaces",
            "VLean.EndToEnd.ReservedNames.bool_described",
            "VLean.EndToEnd.ReservedNames.string_interfaces",
            "VLean.EndToEnd.ReservedNames.string_described",
            "VLean.EndToEnd.ReservedNames.char_interfaces",
            "VLean.EndToEnd.ReservedNames.char_described",
            "VLean.EndToEnd.ReservedNames.list_interfaces",
            "VLean.EndToEnd.ReservedNames.list_described",
            "VLean.EndToEnd.ReservedNames.eq_interfaces",
            "VLean.EndToEnd.ReservedNames.eq_described",
        ],
        "Proof.EndToEnd.Readback.Reserved.Records.Family": [
            "VLean.EndToEnd.ReservedNames.Row.absorb",
            "VLean.EndToEnd.ReservedNames.Interfaces.fold",
            "VLean.EndToEnd.ReservedNames.Entry.Checked.spec",
            "VLean.EndToEnd.ReservedNames.describe",
        ],
        "Proof.EndToEnd.Readback.Reserved.Records.Table": [
            "VLean.EndToEnd.ReservedNames.familyTable_checked",
        ],
        "Proof.EndToEnd.Readback.Reserved.Roots": [
            "VLean.EndToEnd.ReservedNames.pin_root",
            "VLean.EndToEnd.ReservedNames.Description.dimensions",
            "VLean.EndToEnd.ReservedNames.Description.count",
            "VLean.EndToEnd.ReservedNames.root_of_name",
        ],
        "Proof.K.History.Stage.Canonical": [
            "VLean.K.History.ExternalsMatched.of_closed",
            "VLean.K.History.Stage.Canonical.term_congr",
            "VLean.K.History.Batch.authentic_of_step",
            "VLean.K.History.Batch.authentic_of_step_closed",
        ],
        "Proof.K.History.Stage.Canonical.Counterexample": [
            "VLean.K.History.Stage.Canonical.Counterexample.reaches",
            "VLean.K.History.Stage.Canonical.Counterexample.step",
            "VLean.K.History.Stage.Canonical.Counterexample.slot_injective",
            "VLean.K.History.Stage.Canonical.Counterexample.name_injective",
            "VLean.K.History.Stage.Canonical.Counterexample.good",
            "VLean.K.History.Stage.Canonical.Counterexample.admitted",
            "VLean.K.History.Stage.Canonical.Counterexample.bound",
            "VLean.K.History.Stage.Canonical.Counterexample.labels",
            "VLean.K.History.Stage.Canonical.Counterexample.suffix",
            "VLean.K.History.Stage.Canonical.Counterexample.matched",
            "VLean.K.History.Stage.Canonical.Counterexample.not_authentic",
            "VLean.K.History.Stage.Canonical.Counterexample.external_needed",
        ],
        "Proof.K.History.Stage.Canonical.Identities": [
            "VLean.K.History.Stage.Canonical.identity_scoped",
            "VLean.K.History.Stage.Canonical.recursor_unprotected",
        ],
        "Proof.EndToEnd.Readback.Reserved.Catalog.Distinct": [
            "VLean.EndToEnd.ReservedNames.covers",
            "VLean.EndToEnd.ReservedNames.simple",
            "VLean.EndToEnd.ReservedNames.simple_children",
            "VLean.EndToEnd.ReservedNames.Wants.stem_of",
            "VLean.EndToEnd.ReservedNames.Wants.unique",
        ],
        "Proof.K.AxiomSets.Direct": [
            "VLean.K.AxiomSets.DirectSupport.MemberKept.named",
            "VLean.K.AxiomSets.DirectSupport.entry_kept",
            "VLean.K.AxiomSets.DirectSupport.supported_of_members",
            "VLean.K.AxiomSets.DirectSupport.form_kept",
            "VLean.K.AxiomSets.DirectSupport.rule_kept",
            "VLean.K.AxiomSets.DirectSupport.foldPi_kept",
            "VLean.K.AxiomSets.DirectSupport.member_kept",
            "VLean.K.AxiomSets.DirectSupport.direct_raw",
            "VLean.K.AxiomSets.DirectSupport.empty_raw",
            "VLean.K.AxiomSets.DirectSupport.supported",
            "VLean.K.AxiomSets.direct_familySupport",
        ],
        "Proof.K.AxiomSets.Direct.Sets": [
            "VLean.K.AxiomSets.DirectSupport.EmptySet.below",
            "VLean.K.AxiomSets.DirectSupport.EmptySlot.below",
            "VLean.K.AxiomSets.DirectSupport.row_of_publishing",
            "VLean.K.AxiomSets.DirectSupport.read_of_live",
            "VLean.K.AxiomSets.DirectSupport.empty_of_site",
            "VLean.K.AxiomSets.DirectSupport.emptySlot_of_site",
            "VLean.K.AxiomSets.DirectSupport.loop_checked",
            "VLean.K.AxiomSets.DirectSupport.headers_checked",
            "VLean.K.AxiomSets.DirectSupport.field_checked",
            "VLean.K.AxiomSets.DirectSupport.empty_matches",
            "VLean.K.AxiomSets.DirectSupport.ends_of_request",
            "VLean.K.AxiomSets.DirectSupport.ends_of_empty",
            "VLean.K.AxiomSets.DirectSupport.entry_of_row",
            "VLean.K.AxiomSets.DirectSupport.members_of_loop",
            "VLean.K.AxiomSets.DirectSupport.domain_of_request",
        ],
        "Proof.K.AxiomSets.Nested": [
            "VLean.K.AxiomSets.NestedSupport.batch_sets",
            "VLean.K.AxiomSets.NestedSupport.constant_inside",
            "VLean.K.AxiomSets.NestedSupport.root_of_constant",
            "VLean.K.AxiomSets.NestedSupport.nested_family_support",
        ],
        "Proof.K.AxiomSets.Nested.BlockAxioms": [
            "VLean.K.AxiomSets.NestedSupport.Sets.down",
            "VLean.K.AxiomSets.NestedSupport.Sets.up",
            "VLean.K.AxiomSets.NestedSupport.Sets.zero",
            "VLean.K.AxiomSets.NestedSupport.form_of_request",
            "VLean.K.AxiomSets.NestedSupport.block_below",
        ],
        "Proof.K.AxiomSets.Nested.Rows": [
            "VLean.K.AxiomSets.NestedSupport.Sets.joins_down",
            "VLean.K.AxiomSets.NestedSupport.Sets.joins_up",
            "VLean.K.AxiomSets.NestedSupport.Sets.joins",
            "VLean.K.AxiomSets.NestedSupport.commits_below",
            "VLean.K.AxiomSets.NestedSupport.root_below",
            "VLean.K.AxiomSets.NestedSupport.carries_of_row",
            "VLean.K.AxiomSets.NestedSupport.Carries.request",
            "VLean.K.AxiomSets.NestedSupport.Carries.set",
            "VLean.K.AxiomSets.NestedSupport.Carries.expr",
            "VLean.K.AxiomSets.NestedSupport.Carries.union",
            "VLean.K.AxiomSets.NestedSupport.Carries.same",
            "VLean.K.AxiomSets.NestedSupport.former_inside",
            "VLean.K.AxiomSets.NestedSupport.ctor_inside",
            "VLean.K.AxiomSets.NestedSupport.recursor_inside",
            "VLean.K.AxiomSets.NestedSupport.rule_inside",
        ],
        "Proof.K.AxiomSets.Staged": [
            "VLean.K.AxiomSets.Staged.member_set",
            "VLean.K.AxiomSets.Staged.ctor_row",
            "VLean.K.AxiomSets.Staged.published",
            "VLean.K.AxiomSets.Staged.rule_row",
            "VLean.K.AxiomSets.Staged.slot_set",
            "VLean.K.AxiomSets.Staged.family_support",
        ],
        "Proof.K.AxiomSets.Staged.Rows": [
            "VLean.K.AxiomSets.Staged.active_of_row",
            "VLean.K.AxiomSets.Staged.set_read",
            "VLean.K.AxiomSets.Staged.set_read_at",
            "VLean.K.AxiomSets.Staged.expr_set_at",
            "VLean.K.AxiomSets.Staged.slot_record",
            "VLean.K.AxiomSets.Staged.below_of_equal",
            "VLean.K.AxiomSets.Staged.own_iff",
            "VLean.K.AxiomSets.Staged.expr_below",
            "VLean.K.AxiomSets.Staged.type_below",
            "VLean.K.AxiomSets.Staged.rhs_below",
        ],
        "Proof.K.History.Groups": [
            "VLean.K.History.Groups.groups_of_bound",
        ],
        "Proof.K.History.Groups.Observed": [
            "VLean.K.History.Groups.observed",
            "VLean.K.History.Groups.Observed.prior",
            "VLean.K.History.Groups.Observed.answers",
        ],
        "Proof.K.History.Groups.Table": [
            "VLean.K.History.Groups.Observed.roots_eq",
            "VLean.K.History.Groups.consistent_of_bound",
            "VLean.K.History.Groups.Observed.structure_eq",
            "VLean.K.History.Groups.groups_of_consistent",
        ],
        "Proof.K.History.Stage.Provisional": [
            "VLean.K.History.Batch.staged_provisional",
            "VLean.K.History.Batch.direct_provisional",
        ],
        "Proof.EndToEnd.Readback.Reserved.Packages": [
            "VLean.EndToEnd.ReservedNames.authentic_of_rows",
            "VLean.EndToEnd.ReservedNames.package_policy",
        ],
        "Proof.EndToEnd.ScheduledHistory": [
            "VLean.EndToEnd.rules_of_setup",
            "VLean.EndToEnd.admission_of_schedule",
        ],
        "Proof.K.History.Locality.Family.Stages": [
            "VLean.K.History.Locality.Stages.agreeTypes",
            "VLean.K.History.Locality.Stages.agreeColumns",
            "VLean.K.History.Locality.Stages.pinBefore",
            "VLean.K.History.Locality.Stages.closedTypes",
            "VLean.K.History.Locality.Stages.closedColumns",
            "VLean.K.History.Locality.Stages.of_base",
        ],
        "Proof.K.History.Locality.Family.Judgments": [
            "VLean.K.History.Locality.EntriesKept.recursor",
            "VLean.K.History.Locality.EntriesKept.ctor",
            "VLean.K.History.Locality.lamTailKept",
            "VLean.K.History.Locality.Transfer.check",
            "VLean.K.History.Locality.Transfer.infer",
            "VLean.K.History.Locality.Transfer.red",
            "VLean.K.History.Locality.Transfer.reduces",
            "VLean.K.History.Locality.Transfer.converts",
            "VLean.K.History.Locality.Transfer.hasSort",
            "VLean.K.History.Locality.Transfer.opens",
            "VLean.K.History.Locality.Transfer.equation",
            "VLean.K.History.Locality.Transfer.recursorShape",
            "VLean.K.History.Locality.Transfer.fieldSorts",
            "VLean.K.History.Locality.prefixKept",
            "VLean.K.History.Locality.openingKept",
        ],
        "Proof.K.AxiomSets.Replay": [
            "VLean.K.AxiomSets.Supported.members_kept",
            "VLean.K.AxiomSets.Supported.replay",
            "VLean.K.AxiomSets.PointSupport.replay",
            "VLean.K.AxiomSets.point_support",
        ],
        "Proof.EndToEnd.Readback.Fixed.Member": [
            "VLean.K.Slot.Reserved.address_of_pin",
            "VLean.EndToEnd.fixed_protected",
            "VLean.EndToEnd.ContextAddress.slot_spelled",
            "VLean.EndToEnd.ContextAddress.slot_pin",
            "VLean.EndToEnd.ContextAddress.stored_pin",
            "VLean.EndToEnd.ContextAddress.placed_pin",
            "VLean.EndToEnd.ContextAddress.member_pin",
            "VLean.EndToEnd.ContextAddress.fixed_stored",
            "VLean.EndToEnd.ContextAddress.fixed_member",
        ],
        "Proof.EndToEnd.Readback.Fixed.Member.Pins": [
            "VLean.EndToEnd.Pins.spelled",
        ],
        "Proof.EndToEnd.Readback.Fixed.Member.Spelling": [
            "VLean.EndToEnd.Encoder.absorb_functional",
            "VLean.EndToEnd.Encoder.Spelled.unique",
            "VLean.EndToEnd.Encoder.spelled_of_run",
        ],
        "Proof.EndToEnd.Readback.Fixed.Member.Table": [
            "VLean.EndToEnd.Encoder.memberInfo_spelled",
            "VLean.EndToEnd.Encoder.member_spelled",
            "VLean.EndToEnd.Encoder.block_spelled",
            "VLean.EndToEnd.Encoder.simple_not_member",
            "VLean.EndToEnd.Encoder.ClaimExecution.table_spelled",
            "VLean.EndToEnd.ContextAddress.spelled",
        ],
        "Proof.EndToEnd.Readback.Fixed.Slots": [
            "VLean.EndToEnd.ContextAddress.point_slot_spelled",
            "VLean.EndToEnd.quotient_slot_pin",
            "VLean.EndToEnd.slot_kind",
            "VLean.EndToEnd.ContextAddress.protected_slot",
            "VLean.EndToEnd.ContextAddress.fixed_slot",
        ],
        "Proof.EndToEnd.Readback.Fixed.Slots.Table": [
            "VLean.EndToEnd.Encoder.simple_points",
            "VLean.EndToEnd.Encoder.ClaimExecution.table_points",
            "VLean.EndToEnd.ContextAddress.point_spelled",
        ],
        "Proof.EndToEnd.Readback.Fixed.Slots.Tag": [
            "VLean.K.History.Batch.point_tag",
        ],
        "Proof.EndToEnd.Readback.Permissions.Assignment": [
            "VLean.EndToEnd.Permissions.Dependency.cases",
            "VLean.EndToEnd.Permissions.Dependency.plain_name",
            "VLean.EndToEnd.Permissions.Dependency.assigned",
            "VLean.EndToEnd.Permissions.permission_name",
        ],
        "Proof.EndToEnd.Readback.Permissions.Names": [
            "VLean.EndToEnd.Permissions.names_exact",
            "VLean.EndToEnd.Permissions.scheduled_cases",
            "VLean.EndToEnd.Permissions.Wants.listed",
            "VLean.EndToEnd.Permissions.Wants.stem_of",
            "VLean.EndToEnd.Permissions.Wants.ne_num",
            "VLean.EndToEnd.Permissions.Wants.ne_suffix",
            "VLean.EndToEnd.Permissions.Wants.named",
            "VLean.EndToEnd.Permissions.Wants.plain",
            "VLean.EndToEnd.Permissions.Wants.not_child",
            "VLean.EndToEnd.Permissions.Wants.unique",
            "VLean.EndToEnd.Permissions.Wants.name_unique",
            "VLean.EndToEnd.Permissions.Wants.apart",
            "VLean.EndToEnd.Permissions.Wants.ne_reserved",
            "VLean.EndToEnd.Permissions.readable",
            "VLean.EndToEnd.Permissions.propext_wanted",
            "VLean.EndToEnd.Permissions.choice_wanted",
            "VLean.EndToEnd.Permissions.sound_reserved",
            "VLean.EndToEnd.Permissions.Wants.paired",
        ],
        "Proof.EndToEnd.Readback.Permissions.Names.Families": [
            "VLean.EndToEnd.Permissions.Run.step",
            "VLean.EndToEnd.Permissions.family_of_opening",
            "VLean.EndToEnd.Permissions.Dependency.opening",
            "VLean.EndToEnd.Permissions.Dependency.paired",
            "VLean.EndToEnd.Permissions.Family.under",
            "VLean.EndToEnd.Permissions.Family.pair",
            "VLean.EndToEnd.Permissions.Family.pairAt",
            "VLean.EndToEnd.Permissions.Family.link",
            "VLean.EndToEnd.Permissions.Family.plain",
        ],
        "Proof.EndToEnd.Readback.Permissions.Names.Point": [
            "VLean.EndToEnd.Permissions.axiom_point",
            "VLean.EndToEnd.Permissions.axiom_record",
        ],
        "Proof.EndToEnd.Readback.Permissions.Names.Schedule": [
            "VLean.EndToEnd.Permissions.opening_iff",
            "VLean.EndToEnd.Permissions.Run.unique",
            "VLean.EndToEnd.Permissions.opening_unique",
            "VLean.EndToEnd.Permissions.Dependency.unique",
            "VLean.EndToEnd.Permissions.Run.parts",
            "VLean.EndToEnd.Permissions.opening_name",
            "VLean.EndToEnd.Permissions.Dependency.named",
        ],
        "Proof.EndToEnd.Readback.Permissions.Names.Setup": [
            "VLean.EndToEnd.Permissions.Dependency.node",
            "VLean.EndToEnd.Permissions.sound_node",
            "VLean.EndToEnd.Permissions.Dependency.pinned",
            "VLean.EndToEnd.Permissions.sound_pinned",
            "VLean.EndToEnd.Permissions.dependency_of_opening",
            "VLean.EndToEnd.Permissions.equality_family",
            "VLean.EndToEnd.Permissions.quotient_dependencies",
        ],
        "Proof.EndToEnd.Readback.Permissions.Point": [
            "VLean.EndToEnd.Permissions.standard_of_opening",
            "VLean.EndToEnd.Permissions.standard_of_permitted",
        ],
        "Proof.EndToEnd.Readback.Permissions.Records": [
            "VLean.EndToEnd.Permissions.family_standard",
            "VLean.EndToEnd.Permissions.family_records",
            "VLean.EndToEnd.Permissions.propext_records",
            "VLean.EndToEnd.Permissions.choice_records",
            "VLean.EndToEnd.Permissions.admitted_records",
        ],
        "Proof.EndToEnd.Readback.Permissions.Records.Block": [
            "VLean.EndToEnd.Permissions.Single.former_mem",
            "VLean.EndToEnd.Permissions.Single.ctor_mem",
            "VLean.EndToEnd.Permissions.Single.recursor_mem",
            "VLean.EndToEnd.Permissions.Committed.single",
            "VLean.EndToEnd.Permissions.entry_of_presents",
            "VLean.EndToEnd.Permissions.records_of_presents",
        ],
        "Proof.EndToEnd.Readback.Permissions.Records.Rows": [
            "VLean.EndToEnd.Permissions.committed_of_opening",
        ],
        "Proof.EndToEnd.Readback.Permissions.Records.Types": [
            "VLean.EndToEnd.Permissions.Commits.signature",
        ],
        "Proof.EndToEnd.Readback.Permissions.Signature": [
            "VLean.EndToEnd.Permissions.within_term",
            "VLean.EndToEnd.Permissions.signature_of_opening",
        ],
        "Proof.K.AxiomSets.Source": [
            "VLean.K.AxiomSets.Source.below_iff",
            "VLean.K.AxiomSets.Source.source_requests",
            "VLean.K.AxiomSets.Source.reads_of_source",
            "VLean.K.AxiomSets.Source.read_eq",
            "VLean.K.AxiomSets.Source.requests_of_active",
            "VLean.K.AxiomSets.Source.slotBelow_of_requests",
            "VLean.K.AxiomSets.Source.within_of_active",
            "VLean.K.AxiomSets.Source.within_of_source",
            "VLean.K.AxiomSets.Source.within_iff",
            "VLean.K.AxiomSets.Source.local_of_type",
            "VLean.K.AxiomSets.Source.statement_bound",
            "VLean.K.AxiomSets.Source.exported_of_import",
            "VLean.K.AxiomSets.Source.within_origin",
            "VLean.K.AxiomSets.Source.statement_within",
        ],
        "Proof.K.AxiomSets.Source.Check": [
            "VLean.K.AxiomSets.Source.rejected_of_only",
        ],
        "Proof.K.AxiomSets.Source.Rows": [
            "VLean.K.AxiomSets.Source.limbs_read",
            "VLean.K.AxiomSets.Source.declaration_of_source",
            "VLean.K.AxiomSets.Source.local_listed",
            "VLean.K.AxiomSets.Source.local_air",
            "VLean.K.AxiomSets.Source.requests_of_row",
        ],
        "Proof.K.AxiomSets.Theorem": [
            "VLean.K.AxiomSets.point_transfer",
            "VLean.K.AxiomSets.theorem_transfer",
            "VLean.K.AxiomSets.point_checked_before",
            "VLean.K.AxiomSets.point_transfer_before",
            "VLean.K.AxiomSets.theorem_transfer_before",
        ],
        "Proof.K.AxiomSets.Theorem.Checked": [
            "VLean.K.AxiomSets.PointChecked.step",
            "VLean.K.AxiomSets.PointChecked.replay",
            "VLean.K.AxiomSets.PointChecked.typed",
            "VLean.K.ExportCore.ActiveRow.point_checked",
        ],
        "Proof.K.AxiomSets.Theorem.Own": [
            "VLean.K.AxiomSets.fresh_of_kept",
            "VLean.K.AxiomSets.theorem_within",
            "VLean.K.AxiomSets.fresh_of_within",
        ],
        "Proof.K.History.Projection": [
            "VLean.K.Replay.own",
            "VLean.K.Replay.owns",
            "VLean.K.Projection.retained",
            "VLean.K.Projection.typed",
            "VLean.K.Projection.recItem",
            "VLean.K.Projection.ctorOf",
            "VLean.K.Projection.agreement",
            "VLean.K.Projection.closed",
        ],
        "Proof.K.History.Projection.Origins": [
            "VLean.K.History.Projection.Placed.empty",
            "VLean.K.History.Projection.Placed.add",
            "VLean.K.History.Projection.placed",
            "VLean.K.History.Projection.typed_iff",
            "VLean.K.History.Projection.owner_unique",
        ],
        "Proof.K.History.Projection.Published": [
            "VLean.K.History.Projection.entryPosition",
            "VLean.K.History.Projection.roles_eq",
            "VLean.K.History.Projection.roles_agree",
        ],
        "Proof.K.History.Projection.Retention": [
            "VLean.K.Projection.ordinary",
            "VLean.K.Projection.nested",
            "VLean.K.Projection.admitted",
            "VLean.K.Projection.point",
        ],
        "Proof.K.History.Projection.Steps": [
            "VLean.K.History.Projection.owns_point",
            "VLean.K.History.Projection.owns_quotient",
            "VLean.K.History.Projection.adds_point",
            "VLean.K.History.Projection.adds_quotient",
            "VLean.K.History.Projection.scoped_point",
            "VLean.K.History.Projection.scoped_quotient",
            "VLean.K.History.Projection.owns_family",
            "VLean.K.History.Projection.entry_found",
            "VLean.K.History.Projection.entry_missing",
            "VLean.K.History.Projection.total_published",
            "VLean.K.History.Projection.total_unpublished",
            "VLean.K.History.Projection.adds_family",
            "VLean.K.History.Projection.scoped_family",
            "VLean.K.History.Projection.owns_nested",
            "VLean.K.History.Projection.owns_nested_split",
            "VLean.K.History.Projection.adds_nested",
            "VLean.K.History.Projection.scoped_nested",
            "VLean.K.History.Projection.own_scoped",
        ],
        "Proof.EndToEnd.Readback.Match.Block": [
            "VLean.EndToEnd.Encoder.Member.Fits.before_past",
            "VLean.EndToEnd.Encoder.block_reading",
            "VLean.EndToEnd.Encoder.BlockReading.row",
            "VLean.EndToEnd.Encoder.BlockReading.row_at",
            "VLean.EndToEnd.Encoder.BlockReading.exposes",
            "VLean.EndToEnd.Encoder.BlockReading.exposed_eq",
            "VLean.EndToEnd.Encoder.BlockReading.address_eq",
            "VLean.EndToEnd.Encoder.BlockReading.root_eq",
            "VLean.EndToEnd.Encoder.BlockReading.lookup",
            "VLean.EndToEnd.Encoder.BlockReading.lookup_relative",
            "VLean.EndToEnd.Encoder.block_exposes",
        ],
        "Proof.EndToEnd.Readback.Match.Block.Coordinates": [
            "VLean.EndToEnd.Encoder.Member.Fits.coords",
            "VLean.EndToEnd.Encoder.Member.Earlier.before",
            "VLean.EndToEnd.Encoder.inspectBlock_numbered",
            "VLean.EndToEnd.Encoder.BlockShape.Numbered.former",
            "VLean.EndToEnd.Encoder.BlockShape.Numbered.constructor",
            "VLean.EndToEnd.Encoder.BlockShape.Numbered.recursor",
            "VLean.EndToEnd.Encoder.BlockShape.Numbered.role",
            "VLean.EndToEnd.Encoder.BlockShape.Numbered.sorted",
        ],
        "Proof.EndToEnd.Readback.Match.Block.Rows": [
            "VLean.EndToEnd.Encoder.object_small",
            "VLean.EndToEnd.Encoder.member_absorb",
            "VLean.EndToEnd.Encoder.entry_of_run",
            "VLean.EndToEnd.Encoder.item_of_run",
            "VLean.EndToEnd.Encoder.rows_of_passes",
        ],
        "Proof.EndToEnd.Readback.Match.Info": [
            "VLean.EndToEnd.Encoder.InfoRun.reading",
            "VLean.EndToEnd.Encoder.InfoRun.former",
            "VLean.EndToEnd.Encoder.InfoRun.constructor",
            "VLean.EndToEnd.Encoder.InfoRun.recursor",
            "VLean.EndToEnd.Encoder.InfoRun.opening",
        ],
        "Proof.EndToEnd.Readback.Match.Info.Rules": [
            "VLean.EndToEnd.Encoder.rule_opening",
            "VLean.EndToEnd.Encoder.rules_opening",
            "VLean.EndToEnd.Encoder.rules_fields",
        ],
        "Proof.EndToEnd.Readback.Match.Point": [
            "VLean.EndToEnd.point_source",
            "VLean.EndToEnd.sealed_dependency",
            "VLean.EndToEnd.point_dependency",
            "VLean.EndToEnd.sorryFixed_of_labels",
        ],
        "Proof.EndToEnd.Readback.Match.Point.Encoded": [
            "VLean.EndToEnd.Encoder.EncodedAt.prior_lookup",
            "VLean.EndToEnd.Encoder.ClaimExecution.encoded_at",
        ],
        "Proof.EndToEnd.Readback.Match.Point.Opening": [
            "VLean.EndToEnd.Encoder.point_opening",
            "VLean.EndToEnd.Encoder.EncodedAt.point",
        ],
        "Proof.EndToEnd.Readback.Match.Point.Permitted": [
            "VLean.EndToEnd.Encoder.Resolved.permitted",
            "VLean.EndToEnd.Encoder.permitted_constants",
        ],
        "Proof.EndToEnd.Readback.Match.Point.Record": [
            "VLean.EndToEnd.PointAgrees.axiomInfo",
            "VLean.EndToEnd.PointAgrees.thmInfo",
            "VLean.EndToEnd.PointAgrees.defnInfo",
            "VLean.EndToEnd.refers_of_mentions",
            "VLean.EndToEnd.PointAgrees.body_total",
            "VLean.EndToEnd.point_constants",
            "VLean.EndToEnd.axiom_source",
            "VLean.EndToEnd.opaque_source",
            "VLean.EndToEnd.theorem_source",
            "VLean.EndToEnd.definition_source",
        ],
        "Proof.EndToEnd.Readback.Match.Point.Sorry": [
            "VLean.EndToEnd.sorry_axiom_unmatched",
        ],
        "Proof.EndToEnd.Readback.Match.Positions": [
            "VLean.EndToEnd.Encoder.recursor_mem",
            "VLean.EndToEnd.Encoder.AtPosition.mem",
            "VLean.EndToEnd.Encoder.BlockReading.address_at",
            "VLean.EndToEnd.Encoder.BlockReading.coordinates",
            "VLean.EndToEnd.Encoder.BlockReading.same_counts",
            "VLean.EndToEnd.Encoder.BlockReading.positions_of_shape",
            "VLean.EndToEnd.Encoder.BlockReading.positions",
        ],
        "Proof.EndToEnd.Readback.Match.Positions.Addresses": [
            "VLean.K.History.Reuse.Shape.coordinates",
        ],
        "Proof.EndToEnd.Readback.Match.Positions.Counts": [
            "VLean.EndToEnd.Encoder.inspectBlock_minors",
            "VLean.EndToEnd.Encoder.BlockShape.Numbered.holds",
        ],
        "Proof.EndToEnd.Readback.Match.Positions.Headers": [
            "VLean.EndToEnd.Encoder.BlockReading.counted",
        ],
        "Proof.EndToEnd.Readback.Match.Quotient": [
            "VLean.EndToEnd.quotient_pins_open",
            "VLean.EndToEnd.quotient_of_opening",
            "VLean.EndToEnd.quotient_references",
            "VLean.EndToEnd.quotient_coverage",
            "VLean.EndToEnd.quotient_dependency",
        ],
        "Proof.EndToEnd.Readback.Match.Quotient.Record": [
            "VLean.EndToEnd.renameQuotient",
            "VLean.EndToEnd.matchPublishedQuotient",
        ],
        "Proof.EndToEnd.Readback.Match.Quotient.Table": [
            "VLean.EndToEnd.Encoder.quotient_owner",
            "VLean.EndToEnd.Encoder.ClaimExecution.quotient_package",
        ],
        "Proof.EndToEnd.Readback.Match.Relative": [
            "VLean.EndToEnd.Match.stored_interface",
            "VLean.EndToEnd.Match.stored_type",
            "VLean.EndToEnd.Match.table_rule",
            "VLean.EndToEnd.Match.nested_rule",
        ],
        "Proof.EndToEnd.Readback.Match.Relative.Slot": [
            "VLean.EndToEnd.Match.relativeSlot_local",
            "VLean.EndToEnd.Match.relativeSlot_other",
            "VLean.EndToEnd.Match.relativeSlot_refers",
            "VLean.EndToEnd.Match.reads_relative",
            "VLean.EndToEnd.Match.bound_root",
        ],
        "Proof.EndToEnd.Readback.Match.Structural": [
            "VLean.EndToEnd.ContextAddress.interface_eq",
            "VLean.EndToEnd.compatible_of_context",
        ],
        "Proof.EndToEnd.Readback.Match.Table": [
            "VLean.EndToEnd.Encoder.Resolved.constant_names",
            "VLean.EndToEnd.Encoder.Resolved.context_names",
            "VLean.EndToEnd.Encoder.table_keys",
            "VLean.EndToEnd.Encoder.table_lookup_iff_constant",
            "VLean.EndToEnd.Encoder.fold_extends",
            "VLean.EndToEnd.Encoder.table_prefix",
            "VLean.EndToEnd.Encoder.table_lookup_of_prefix",
            "VLean.EndToEnd.ContextAddress.names_iff",
            "VLean.EndToEnd.ContextAddress.of_block_record",
        ],
        "Proof.EndToEnd.Selection": [
            "VLean.EndToEnd.Selection.empty",
            "VLean.EndToEnd.Selection.extend",
            "VLean.EndToEnd.SelectionSetup.point_authentic",
            "VLean.EndToEnd.Selection.point",
        ],
        "Proof.EndToEnd.Selection.Batch": [
            "VLean.EndToEnd.Selection.backed",
            "VLean.EndToEnd.Selection.rules",
            "VLean.EndToEnd.Selection.select",
        ],
        "Proof.EndToEnd.Selection.Point": [
            "VLean.EndToEnd.Selection.meet",
            "VLean.EndToEnd.Selection.widen",
            "VLean.EndToEnd.Selection.mono_blocks",
            "VLean.EndToEnd.Selection.point_step",
        ],
        "Proof.EndToEnd.Selection.Rank": [
            "VLean.EndToEnd.Selection.typed_extend",
            "VLean.EndToEnd.Selection.Available.extend",
            "VLean.EndToEnd.Selection.available",
            "VLean.EndToEnd.Selection.Available.all",
        ],
        "Proof.EndToEnd.Selection.Schedule": [
            "VLean.EndToEnd.Selection.schedule",
            "VLean.EndToEnd.Selection.target",
        ],
        "Proof.EndToEnd.Selection.Source": [
            "VLean.EndToEnd.Selection.Selected.extend",
            "VLean.EndToEnd.Selection.within_at",
            "VLean.EndToEnd.Selection.step_of_rows",
        ],
        "Proof.K.AxiomSets.Prior": [
            "VLean.K.AxiomSets.Prior.mono",
            "VLean.K.AxiomSets.Prior.of_type",
            "VLean.K.AxiomSets.Prior.references_of_check",
            "VLean.K.AxiomSets.point_references_prior",
        ],
        "Proof.K.AxiomSets.Prior.Rows": [
            "VLean.K.AxiomSets.Prior.Rows.references_of_check",
        ],
        "Proof.K.AxiomSets.Prior.Scope": [
            "VLean.K.AxiomSets.Prior.references_of_open",
            "VLean.K.AxiomSets.Prior.references_of_import",
        ],
        "Proof.EndToEnd.Readback.Match": [
            "VLean.EndToEnd.match_of_located",
            "VLean.EndToEnd.Selection.slice",
        ],
        "Proof.EndToEnd.Readback.Match.Data": [
            "VLean.EndToEnd.Match.stored_signature",
            "VLean.EndToEnd.Match.indAt_opening",
            "VLean.EndToEnd.Match.ctorAt_opening",
            "VLean.EndToEnd.Match.placed_of_presents",
            "VLean.EndToEnd.Match.former_counts",
            "VLean.EndToEnd.Match.constructor_counts",
            "VLean.EndToEnd.Match.former_match",
            "VLean.EndToEnd.Match.constructor_match",
        ],
        "Proof.EndToEnd.Readback.Match.Data.Record": [
            "VLean.EndToEnd.Match.Signature.header",
            "VLean.EndToEnd.Match.Signature.former",
            "VLean.EndToEnd.Match.Signature.constructor",
            "VLean.EndToEnd.Match.inspected_parent",
        ],
        "Proof.EndToEnd.Readback.Match.Data.Support": [
            "VLean.EndToEnd.Match.former_entry",
            "VLean.EndToEnd.Match.ctor_entry",
            "VLean.EndToEnd.Match.Support.mono",
            "VLean.EndToEnd.Match.nested_support",
            "VLean.EndToEnd.Match.family_support",
            "VLean.EndToEnd.Match.block_support",
        ],
        "Proof.EndToEnd.Readback.Match.Family": [
            "VLean.EndToEnd.ScopedBlock.record_match",
            "VLean.EndToEnd.family_dependency",
        ],
        "Proof.EndToEnd.Readback.Match.Family.Kinds": [
            "VLean.EndToEnd.Encoder.inspectBlock_former_kind",
            "VLean.EndToEnd.Encoder.inspectBlock_constructor_kind",
            "VLean.EndToEnd.Encoder.inspectBlock_recursor_kind",
        ],
        "Proof.EndToEnd.Readback.Match.Family.Placed": [
            "VLean.EndToEnd.Match.presents_of_opening",
            "VLean.EndToEnd.Match.placed_of_opening",
        ],
        "Proof.EndToEnd.Readback.Match.Recursor": [
            "VLean.EndToEnd.Match.readerNames_declared",
            "VLean.EndToEnd.Match.renamed_term",
            "VLean.EndToEnd.Match.slot_address",
            "VLean.EndToEnd.Match.RecursorSource.constantMatch",
            "VLean.EndToEnd.Match.family_constantMatch",
            "VLean.EndToEnd.Match.nested_constantMatch",
        ],
        "Proof.EndToEnd.Readback.Match.Recursor.Inspect": [
            "VLean.EndToEnd.Encoder.inspectBlock_recursor",
        ],
        "Proof.EndToEnd.Readback.Match.Recursor.References": [
            "VLean.EndToEnd.Match.Support.refs_beforeAbs",
            "VLean.EndToEnd.Match.Support.refs_abs",
            "VLean.EndToEnd.Match.Support.refs_apps",
            "VLean.EndToEnd.Match.Support.refs_beforeClosePi",
            "VLean.EndToEnd.Match.Support.refs_closeLam",
            "VLean.EndToEnd.Match.Support.refs_lamPrefix",
            "VLean.EndToEnd.Match.Support.refs_beforeFoldPi",
            "VLean.EndToEnd.Match.Support.family_refs",
        ],
        "Proof.EndToEnd.Readback.Match.Recursor.Source": [
            "VLean.EndToEnd.Match.ordinary_recursors",
            "VLean.EndToEnd.Match.family_source",
            "VLean.EndToEnd.Match.nested_source",
        ],
        "Proof.EndToEnd.Readback.Match.Recursor.Support": [
            "VLean.EndToEnd.Match.Support.Declares.cons",
            "VLean.EndToEnd.Match.Support.RecursorRefs.mono",
            "VLean.EndToEnd.Match.Support.family_supported",
            "VLean.EndToEnd.Match.Support.noProj_of_instantiate1",
            "VLean.EndToEnd.Match.Support.inferAt_noProj",
            "VLean.EndToEnd.Match.Support.references_of_noProj",
            "VLean.EndToEnd.Match.Support.RecordRefs.mono",
            "VLean.EndToEnd.Match.Support.nested_refs",
            "VLean.EndToEnd.Match.Support.nested_supported",
            "VLean.EndToEnd.Match.Support.rule_ctor_declared",
        ],
        "Proof.EndToEnd.Readback.Match.Scope": [
            "VLean.EndToEnd.scopeNames_context",
            "VLean.EndToEnd.scopeNames_address",
            "VLean.EndToEnd.scopeNames_term",
            "VLean.EndToEnd.ScopedBlock.under",
            "VLean.EndToEnd.block_scope",
            "VLean.EndToEnd.admitted_block_scope",
        ],
        "Proof.EndToEnd.Readback.Match.Scope.Address": [
            "VLean.EndToEnd.Encoder.EncodedAt.block",
            "VLean.EndToEnd.Encoder.BlockReading.lookup_final",
            "VLean.EndToEnd.Encoder.BlockReading.row_of_name",
            "VLean.EndToEnd.ContextAddress.not_local",
            "VLean.EndToEnd.ContextAddress.relativeSlot",
        ],
        "Proof.EndToEnd.Selection.Eligible": [
            "VLean.EndToEnd.Selection.mask_allows",
            "VLean.EndToEnd.Selection.eligible_of_allows",
            "VLean.EndToEnd.Selection.successor_of_zero",
            "VLean.EndToEnd.Selection.mask_eq",
            "VLean.EndToEnd.Selection.eligible",
        ],
        "Proof.EndToEnd.Selection.Exports": [
            "VLean.EndToEnd.Selection.ready_export",
        ],
        "Proof.EndToEnd.Selection.Inputs": [
            "VLean.EndToEnd.Selection.Ready.extend",
            "VLean.EndToEnd.Selection.Inputs.extend",
            "VLean.EndToEnd.Selection.ready_declaration",
            "VLean.EndToEnd.Selection.agree_after_temporary",
        ],
        "Proof.EndToEnd.Selection.Transfer": [
            "VLean.EndToEnd.Selection.mask_agrees",
            "VLean.EndToEnd.Selection.mask_closed",
            "VLean.EndToEnd.Selection.mask_transfer",
        ],
        "Proof.K.AxiomSets.Prior.Direct": [
            "VLean.K.AxiomSets.Prior.kept_of_references",
            "VLean.K.AxiomSets.direct_kept_first",
            "VLean.K.AxiomSets.direct_kept",
        ],
        "Proof.K.AxiomSets.Prior.Direct.Field": [
            "VLean.K.AxiomSets.Prior.last_lt_of_span",
            "VLean.K.AxiomSets.Prior.references_before_span",
            "VLean.K.AxiomSets.Prior.field_references",
        ],
        "Proof.K.AxiomSets.Prior.Staged": [
            "VLean.K.AxiomSets.staged_references",
            "VLean.K.AxiomSets.staged_kept",
        ],
        "Proof.K.AxiomSets.Prior.Staged.Calls": [
            "VLean.K.AxiomSets.Prior.Staged.references_calls",
        ],
        "Proof.K.AxiomSets.Prior.Staged.Terms": [
            "VLean.K.AxiomSets.Prior.Staged.kept_of_references",
            "VLean.K.AxiomSets.Prior.Staged.references_abs",
            "VLean.K.AxiomSets.Prior.Staged.references_before_abs",
            "VLean.K.AxiomSets.Prior.Staged.references_apps",
            "VLean.K.AxiomSets.Prior.Staged.references_before_pi",
            "VLean.K.AxiomSets.Prior.Staged.references_lam",
            "VLean.K.AxiomSets.Prior.Staged.references_call",
            "VLean.K.AxiomSets.Prior.Staged.references_rule",
        ],
        "Proof.K.AxiomSets.Prior.Staged.Types": [
            "VLean.K.AxiomSets.Prior.Staged.formation_checked",
            "VLean.K.AxiomSets.Prior.Staged.former_checked",
            "VLean.K.AxiomSets.Prior.Staged.recursor_checked",
            "VLean.K.AxiomSets.Prior.Staged.ctor_checked",
            "VLean.K.AxiomSets.Prior.Staged.known_of_type",
            "VLean.K.AxiomSets.Prior.Staged.known_of_check",
        ],
        "Proof.K.Judgment.Arithmetic.Enabled": [
            "VLean.K.Judgment.Arithmetic.Site.axioms_read",
            "VLean.K.Judgment.Arithmetic.Site.enabled",
            "VLean.K.Judgment.Arithmetic.enabled_of_provider",
            "VLean.K.Judgment.Arithmetic.RowReads.masked",
            "VLean.K.Judgment.Arithmetic.Reads.implicit_masked",
        ],
        "Proof.K.Judgment.Arithmetic.Implicit": [
            "VLean.K.Judgment.Arithmetic.sites_listed",
            "VLean.K.Judgment.Arithmetic.Reads.implicit",
        ],
        "Proof.K.Judgment.Eligible": [
            "VLean.K.Judgment.Eligible.mono",
            "VLean.K.Judgment.Eligible.all",
            "VLean.K.Judgment.LiteralTyping.ReadsPin.masked",
        ],
        "Proof.K.Judgment.LiteralTyping.Masked": [
            "VLean.K.Judgment.LiteralTyping.check_literal_masked",
            "VLean.K.Judgment.LiteralTyping.infer_literal_masked",
        ],
        "Proof.K.Judgment.LiteralTyping.Masked.Rows": [
            "VLean.K.Judgment.LiteralTyping.Member.empty_of_row",
            "VLean.K.Judgment.LiteralTyping.Member.Active.enabled",
            "VLean.K.Judgment.LiteralTyping.Shape.enabled",
        ],
        "Proof.K.Judgment.StringRules.Axioms": [
            "VLean.K.Judgment.StringRules.active_of_axioms",
            "VLean.K.Judgment.StringRules.Constant.empty_axioms",
            "VLean.K.Judgment.StringRules.Constant.enabled",
            "VLean.K.Judgment.StringRules.masked_pin",
            "VLean.K.Judgment.StringRules.Reads.masked",
        ],
        "Proof.EndToEnd.Selection.Archive": [
            "VLean.EndToEnd.Selection.Introduced.extend",
            "VLean.EndToEnd.Selection.introduced",
            "VLean.EndToEnd.Selection.Archive.sources",
            "VLean.EndToEnd.Selection.Sources.extend",
            "VLean.EndToEnd.Selection.Sources.complete",
        ],
        "Proof.EndToEnd.Selection.FamilyPins": [
            "VLean.EndToEnd.Selection.FamilyPins.allows",
            "VLean.EndToEnd.Selection.FamilyPins.eligible_of_known",
            "VLean.EndToEnd.Selection.direct_eligible",
            "VLean.EndToEnd.Selection.staged_eligible",
        ],
        "Proof.EndToEnd.Selection.FamilyPins.Direct": [
            "VLean.EndToEnd.Selection.FamilyPins.direct_known_of_type",
        ],
        "Proof.EndToEnd.Selection.FamilyPins.Successor": [
            "VLean.EndToEnd.Selection.FamilyPins.successor_entry",
        ],
        "Proof.EndToEnd.Selection.FamilyTransfer": [
            "VLean.EndToEnd.Selection.transfer_family",
        ],
        "Proof.EndToEnd.Selection.FamilyTransfer.Stages": [
            "VLean.EndToEnd.Selection.FamilyTransfer.keptBoth",
            "VLean.EndToEnd.Selection.FamilyTransfer.scopeBoth",
            "VLean.EndToEnd.Selection.FamilyTransfer.membersCommon",
            "VLean.EndToEnd.Selection.FamilyTransfer.forward",
            "VLean.EndToEnd.Selection.FamilyTransfer.shared",
            "VLean.EndToEnd.Selection.FamilyTransfer.Common.selected",
            "VLean.EndToEnd.Selection.FamilyTransfer.agree",
            "VLean.EndToEnd.Selection.FamilyTransfer.closed",
            "VLean.EndToEnd.Selection.FamilyTransfer.replay",
        ],
        "Proof.EndToEnd.Selection.Fixed": [
            "VLean.EndToEnd.Selection.recorded_of_active",
            "VLean.EndToEnd.Selection.recorded_of_stored",
            "VLean.EndToEnd.Selection.recorded_of_placed",
            "VLean.EndToEnd.Selection.recorded_of_origin",
            "VLean.EndToEnd.Selection.Archive.typed_implies_record",
            "VLean.EndToEnd.Selection.Archive.typed_slot",
            "VLean.EndToEnd.Selection.Archive.protected",
            "VLean.EndToEnd.Selection.Archive.fixed",
            "VLean.EndToEnd.Selection.Archive.protected_agrees",
            "VLean.EndToEnd.Selection.Archive.fixed_agrees",
            "VLean.EndToEnd.Selection.Archive.fixed_iff",
        ],
        "Proof.EndToEnd.Selection.Formation": [
            "VLean.EndToEnd.Selection.extend_package",
            "VLean.EndToEnd.Selection.add_family",
            "VLean.EndToEnd.Selection.familyMask_eq",
            "VLean.EndToEnd.Selection.familyMask_own",
        ],
        "Proof.EndToEnd.Selection.Nested.Sources": [
            "VLean.EndToEnd.Selection.group_owner",
            "VLean.EndToEnd.Selection.group_selected",
            "VLean.EndToEnd.Selection.source_valid",
            "VLean.EndToEnd.Selection.transfer_sources",
        ],
        "Proof.EndToEnd.Selection.Ordinary": [
            "VLean.EndToEnd.Selection.replay_ordinary",
        ],
        "Proof.EndToEnd.Selection.Packages": [
            "VLean.EndToEnd.Selection.rules_of_presents",
            "VLean.EndToEnd.Selection.replay_package",
            "VLean.EndToEnd.Selection.family_rows",
        ],
        "Proof.EndToEnd.Selection.Quotient": [
            "VLean.EndToEnd.Selection.quotient_step_of_history",
            "VLean.EndToEnd.Selection.quotient_step",
        ],
        "Proof.EndToEnd.Selection.Quotient.Closure": [
            "VLean.EndToEnd.Selection.family_of_eq",
            "VLean.EndToEnd.Selection.Equality.matched",
            "VLean.EndToEnd.Selection.keeps",
            "VLean.EndToEnd.Selection.vacant",
            "VLean.EndToEnd.Selection.newNames",
            "VLean.EndToEnd.Selection.canonical_at",
            "VLean.EndToEnd.Selection.add",
            "VLean.EndToEnd.Selection.owned",
            "VLean.EndToEnd.Selection.reach_eq",
            "VLean.EndToEnd.Selection.eq_facts",
            "VLean.EndToEnd.Selection.quotient_named",
            "VLean.EndToEnd.Selection.quotient_reads",
            "VLean.EndToEnd.Selection.quotient",
            "VLean.EndToEnd.Selection.reach_quotient",
        ],
        "Proof.EndToEnd.Selection.Quotient.Equality": [
            "VLean.EndToEnd.Selection.Equality.certified",
            "VLean.EndToEnd.Selection.Equality.admission",
        ],
        "Proof.EndToEnd.Selection.Quotient.Identity": [
            "VLean.EndToEnd.Selection.Equality.block_of_step",
        ],
        "Proof.EndToEnd.Selection.Quotient.Templates": [
            "VLean.EndToEnd.Selection.Templates.former",
            "VLean.EndToEnd.Selection.Templates.ctor",
            "VLean.EndToEnd.Selection.Templates.lift",
            "VLean.EndToEnd.Selection.Templates.ind",
            "VLean.EndToEnd.Selection.Templates.checked",
        ],
        "Proof.EndToEnd.Selection.Rename": [
            "VLean.EndToEnd.Selection.typedVisible_subset",
            "VLean.EndToEnd.Selection.target_agrees",
            "VLean.EndToEnd.Selection.Archive.renaming",
            "VLean.EndToEnd.Selection.Archive.matching",
        ],
        "Proof.EndToEnd.Selection.Soundness": [
            "VLean.EndToEnd.soundness_of_selection",
        ],
        "Proof.EndToEnd.Selection.Support": [
            "VLean.EndToEnd.Selection.scope_ordinary",
            "VLean.EndToEnd.Selection.ordinary_terms",
            "VLean.EndToEnd.Selection.BlockTerms.ordinary",
            "VLean.EndToEnd.Selection.declared_terms",
            "VLean.EndToEnd.Selection.declared_rows",
            "VLean.EndToEnd.Selection.BlockTerms.transfer",
        ],
        "Proof.K.AxiomSets.Prior.Nested": [
            "VLean.K.AxiomSets.nested_references",
            "VLean.K.AxiomSets.nested_kept",
        ],
        "Proof.K.AxiomSets.Prior.Nested.Infer": [
            "VLean.K.AxiomSets.Prior.Nested.consts_of_instantiate1",
            "VLean.K.AxiomSets.Prior.Nested.consts_of_instantiateList",
            "VLean.K.AxiomSets.Prior.Nested.references_of_consts",
            "VLean.K.AxiomSets.Prior.Nested.references_of_subst",
            "VLean.K.AxiomSets.Prior.Nested.fvb_subst",
            "VLean.K.AxiomSets.Prior.Nested.infer_step",
            "VLean.K.AxiomSets.Prior.Nested.lams_step",
            "VLean.K.AxiomSets.Prior.Nested.names_atHeight",
            "VLean.K.AxiomSets.Prior.Nested.references_of_infer",
        ],
        "Proof.K.AxiomSets.Prior.Nested.Rows": [
            "VLean.K.AxiomSets.Prior.Nested.members_loop",
            "VLean.K.AxiomSets.Prior.Nested.ctors_loop",
            "VLean.K.AxiomSets.Prior.Nested.recs_loop",
            "VLean.K.AxiomSets.Prior.Nested.member_inferred",
            "VLean.K.AxiomSets.Prior.Nested.ctor_inferred",
            "VLean.K.AxiomSets.Prior.Nested.recursor_checked",
            "VLean.K.AxiomSets.Prior.Nested.recursor_inferred",
            "VLean.K.AxiomSets.Prior.Nested.rule_inferred",
        ],
        "Proof.K.AxiomSets.Prior.Nested.View": [
            "VLean.K.AxiomSets.Prior.Nested.constant_of_entry",
            "VLean.K.AxiomSets.Prior.Nested.entry_of_constant",
            "VLean.K.AxiomSets.Prior.Nested.known_of_viewed",
        ],
        "Proof.K.History.Complete": [
            "VLean.K.History.Batch.judgment_at_end",
            "VLean.K.History.Batch.serves_at_end",
        ],
        "Proof.K.History.Complete.Point": [
            "VLean.K.History.Batch.point_rank_lt",
            "VLean.K.History.Batch.point_at_end",
        ],
        "Proof.K.History.Reuse.Source": [
            "VLean.K.History.Reuse.DeclaredBlock.rank_unique",
            "VLean.K.History.Batch.block_of_source",
        ],
        "Proof.K.History.Reuse.Source.Records": [
            "VLean.K.History.Reuse.direct_records",
            "VLean.K.History.Reuse.staged_records",
            "VLean.K.History.Reuse.nested_records",
            "VLean.K.History.Reuse.DeclaredBlock.rank",
        ],
        "Proof.K.History.Reuse.Terms": [
            "VLean.K.History.Reuse.recursor_constant",
            "VLean.K.History.Reuse.Slots.stored",
            "VLean.K.History.Reuse.Shape.overlap_recursor",
            "VLean.K.History.Reuse.Placed.terms",
        ],
        "Proof.K.History.Reuse.Terms.Rules": [
            "VLean.K.History.RuleTable.unique",
            "VLean.K.History.FamilyRules.nested",
            "VLean.K.History.NestedRules.family",
        ],
        "Proof.K.History.Stage.Masked": [
            "VLean.K.History.Stage.masked_all",
            "VLean.K.History.Stage.masked_types",
            "VLean.K.History.Stage.masked_columns",
        ],
        "Proof.EndToEnd.Selection.Basis": [
            "VLean.EndToEnd.Selection.basisPins_label",
            "VLean.EndToEnd.Selection.context_basis_pin",
            "VLean.EndToEnd.Selection.context_nat_pin",
            "VLean.EndToEnd.Selection.context_eq_pin",
        ],
        "Proof.EndToEnd.Selection.Basis.Block": [
            "VLean.EndToEnd.Selection.Basis.Yields.each",
            "VLean.EndToEnd.Selection.Basis.term_node",
            "VLean.EndToEnd.Selection.Basis.plain_node",
            "VLean.EndToEnd.Selection.Basis.former_node",
            "VLean.EndToEnd.Selection.Basis.constructor_node",
            "VLean.EndToEnd.Selection.Basis.rules_node",
            "VLean.EndToEnd.Selection.Basis.recursor_node",
            "VLean.EndToEnd.Selection.Basis.Yields.late",
            "VLean.EndToEnd.Selection.Basis.spec_node",
            "VLean.EndToEnd.Selection.Basis.block_node",
        ],
        "Proof.EndToEnd.Selection.Basis.Node": [
            "VLean.EndToEnd.Selection.Basis.object_node",
            "VLean.EndToEnd.Selection.Basis.Yields.pure",
            "VLean.EndToEnd.Selection.Basis.Yields.mono",
            "VLean.EndToEnd.Selection.Basis.Yields.bind",
            "VLean.EndToEnd.Selection.Basis.Yields.require",
            "VLean.EndToEnd.Selection.Basis.Yields.option",
            "VLean.EndToEnd.Selection.Basis.Yields.mapM",
            "VLean.EndToEnd.Selection.Basis.name_node",
            "VLean.EndToEnd.Selection.Basis.allOk_forall",
            "VLean.EndToEnd.Selection.Basis.renamed_index",
            "VLean.EndToEnd.Selection.Basis.level_node",
            "VLean.EndToEnd.Selection.Basis.levels_node",
            "VLean.EndToEnd.Selection.Basis.expr_node",
        ],
        "Proof.EndToEnd.Selection.Basis.Pins": [
            "VLean.EndToEnd.Selection.Basis.nat_shape",
            "VLean.EndToEnd.Selection.Basis.eq_shape",
            "VLean.EndToEnd.Selection.Basis.copy_of_ok",
            "VLean.EndToEnd.Selection.Basis.nat_copy",
            "VLean.EndToEnd.Selection.Basis.eq_copy",
            "VLean.EndToEnd.Selection.Basis.basis_owner",
        ],
        "Proof.EndToEnd.Selection.Basis.Setup": [
            "VLean.EndToEnd.Selection.Basis.nat_checked",
            "VLean.EndToEnd.Selection.Basis.eq_checked",
            "VLean.EndToEnd.Selection.Basis.entry",
            "VLean.EndToEnd.Selection.Basis.nat_nodes",
            "VLean.EndToEnd.Selection.Basis.eq_node",
        ],
        "Proof.EndToEnd.Selection.Implicit": [
            "VLean.EndToEnd.Selection.located_implicit",
            "VLean.EndToEnd.Selection.dependencies_located",
        ],
        "Proof.EndToEnd.Selection.Literal.History": [
            "VLean.EndToEnd.Selection.Literal.point_safe",
            "VLean.EndToEnd.Selection.Literal.of_match",
        ],
        "Proof.EndToEnd.Selection.Literal.Names": [
            "VLean.EndToEnd.Selection.pins_in_history",
            "VLean.EndToEnd.Selection.nat_char_of_charOfNat",
            "VLean.EndToEnd.Selection.nat_history",
            "VLean.EndToEnd.Selection.string_history",
        ],
        "Proof.EndToEnd.Selection.Literal.Nested": [
            "VLean.EndToEnd.Selection.Literal.nested_safe",
        ],
        "Proof.EndToEnd.Selection.Literal.Ordinary": [
            "VLean.EndToEnd.Selection.Literal.Extends.safe",
            "VLean.EndToEnd.Selection.Literal.columns_extends",
            "VLean.EndToEnd.Selection.Literal.stage_extends",
            "VLean.EndToEnd.Selection.Literal.safe_beforeAbs",
            "VLean.EndToEnd.Selection.Literal.safe_abs",
            "VLean.EndToEnd.Selection.Literal.safe_apps",
            "VLean.EndToEnd.Selection.Literal.safe_beforeClosePi",
            "VLean.EndToEnd.Selection.Literal.safe_closeLam",
            "VLean.EndToEnd.Selection.Literal.safe_lamPrefix",
            "VLean.EndToEnd.Selection.Literal.safe_beforeFoldPi",
            "VLean.EndToEnd.Selection.Literal.members_safe",
            "VLean.EndToEnd.Selection.Literal.family_safe",
        ],
        "Proof.EndToEnd.Selection.Literal.Terms": [
            "VLean.EndToEnd.Selection.Literal.Safe.paid",
            "VLean.EndToEnd.Selection.Literal.of_check",
            "VLean.EndToEnd.Selection.Literal.of_infer",
            "VLean.EndToEnd.Selection.Literal.Safe.move",
        ],
        "Proof.EndToEnd.Selection.PinClosure": [
            "VLean.EndToEnd.Encoder.CanonicalReachable.mem",
            "VLean.EndToEnd.Encoder.CanonicalReachable.declares",
            "VLean.EndToEnd.Encoder.CanonicalReachable.trans",
            "VLean.EndToEnd.Encoder.interfacePins_subset",
            "VLean.EndToEnd.Encoder.matchesDeclaration_names",
            "VLean.EndToEnd.Encoder.resolveClaim_pinSlice",
            "VLean.EndToEnd.Encoder.canonical_owner_unique",
            "VLean.EndToEnd.Encoder.PinSlice.mem_canonical",
            "VLean.EndToEnd.Encoder.PinSlice.closed",
            "VLean.EndToEnd.Encoder.PinSlice.mem_of_reachable",
            "VLean.EndToEnd.Encoder.PinSlice.mem_iff",
            "VLean.EndToEnd.Encoder.resolveClaim_pin_closure",
            "VLean.EndToEnd.Encoder.resolveClaim_pin_matches",
            "VLean.EndToEnd.Encoder.resolveClaim_interface_closure",
        ],
        "Proof.EndToEnd.Selection.Pins": [
            "VLean.EndToEnd.Selection.context_interface_pin",
            "VLean.EndToEnd.Selection.context_literal_pin",
        ],
        "Proof.EndToEnd.Selection.Pins.Application": [
            "VLean.EndToEnd.Encoder.Pin.encoded_value",
            "VLean.EndToEnd.Encoder.Pin.writes_of_run",
        ],
        "Proof.EndToEnd.Selection.Pins.Block": [
            "VLean.EndToEnd.Encoder.Pin.spec_value",
            "VLean.EndToEnd.Encoder.Pin.info_value",
            "VLean.EndToEnd.Encoder.Pin.block_value",
        ],
        "Proof.EndToEnd.Selection.Pins.Check": [
            "VLean.EndToEnd.Encoder.Pin.checkCode_sound",
            "VLean.EndToEnd.Encoder.Pin.checked_entry",
        ],
        "Proof.EndToEnd.Selection.Pins.Checked": [
            "VLean.EndToEnd.Encoder.Pin.table_checked",
        ],
        "Proof.EndToEnd.Selection.Pins.Eval": [
            "VLean.EndToEnd.Encoder.Pin.Faithful.absorb",
            "VLean.EndToEnd.Encoder.Pin.chain_value",
            "VLean.EndToEnd.Encoder.Pin.obj_value",
            "VLean.EndToEnd.Encoder.Pin.name_value",
            "VLean.EndToEnd.Encoder.Pin.level_value",
            "VLean.EndToEnd.Encoder.Pin.levels_value",
            "VLean.EndToEnd.Encoder.Pin.expr_value",
            "VLean.EndToEnd.Encoder.Pin.type_value",
        ],
        "Proof.EndToEnd.Selection.Pins.Inspect": [
            "VLean.EndToEnd.Encoder.Pin.MemberMatch.name",
            "VLean.EndToEnd.Encoder.Pin.MemberMatch.arity",
            "VLean.EndToEnd.Encoder.Pin.inspect_matched",
        ],
        "Proof.EndToEnd.Selection.Pins.Inspect.Record": [
            "VLean.EndToEnd.Encoder.Pin.copy_cases",
            "VLean.EndToEnd.Encoder.Pin.copy_arity",
            "VLean.EndToEnd.Encoder.Pin.copy_cv",
            "VLean.EndToEnd.Encoder.Pin.copy_name",
            "VLean.EndToEnd.Encoder.Pin.copy_invariant",
            "VLean.EndToEnd.Encoder.Pin.copy_recursiveDomain",
        ],
        "Proof.EndToEnd.Selection.Pins.Point": [
            "VLean.EndToEnd.Encoder.Pin.point_value",
            "VLean.EndToEnd.Encoder.Pin.termHash_nodup",
            "VLean.EndToEnd.Encoder.Pin.point_matched",
        ],
        "Proof.EndToEnd.Selection.Pins.Rename": [
            "VLean.EndToEnd.Encoder.Pin.foldl_pair_good",
            "VLean.EndToEnd.Encoder.Pin.obj_good",
            "VLean.EndToEnd.Encoder.Pin.pack_good",
            "VLean.EndToEnd.Encoder.Pin.name_good",
            "VLean.EndToEnd.Encoder.Pin.subst_go_param",
            "VLean.EndToEnd.Encoder.Pin.idxOf?_of_getElem?",
            "VLean.EndToEnd.Encoder.Pin.level_atLps",
            "VLean.EndToEnd.Encoder.Pin.levels_atLps",
            "VLean.EndToEnd.Encoder.Pin.expr_atLps",
            "VLean.EndToEnd.Encoder.Pin.type_atLps",
        ],
        "Proof.EndToEnd.Selection.Pins.Similar": [
            "VLean.EndToEnd.Encoder.Pin.MemberMatch.fields",
            "VLean.EndToEnd.Encoder.Pin.copy_nodup",
            "VLean.EndToEnd.Encoder.Pin.MemberMatch.type_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.members",
            "VLean.EndToEnd.Encoder.Pin.Similar.arity_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.selfTypes_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.relative_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.numIndices_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.constructorCount_eq",
            "VLean.EndToEnd.Encoder.Pin.spec_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.structural_eq",
            "VLean.EndToEnd.Encoder.Pin.info_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.interface_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.bound_eq",
            "VLean.EndToEnd.Encoder.Pin.Similar.member_eq",
        ],
        "Proof.EndToEnd.Selection.Pins.Slice": [
            "VLean.EndToEnd.Encoder.Pin.faithful_of_functional",
            "VLean.EndToEnd.Encoder.Pin.slice_value",
        ],
        "Proof.EndToEnd.Selection.Reach": [
            "VLean.EndToEnd.Selection.avoid_of_ne",
            "VLean.EndToEnd.Selection.avoid_ne",
            "VLean.EndToEnd.Selection.shared_avoid",
            "VLean.EndToEnd.Selection.located_of_dependsOn",
            "VLean.EndToEnd.Selection.located_of_target",
            "VLean.EndToEnd.Selection.ImplicitlyUsed.listed",
            "VLean.EndToEnd.Selection.located_of_implicit",
            "VLean.EndToEnd.Selection.located_of_pins",
        ],
        "Proof.EndToEnd.Selection.Reach.Occurs": [
            "VLean.EndToEnd.Selection.writes_or_literal",
            "VLean.EndToEnd.Selection.Literal.listed",
            "VLean.EndToEnd.Selection.Implicit.listed",
            "VLean.EndToEnd.Selection.not_writes_term",
            "VLean.EndToEnd.Selection.not_writes_rename",
            "VLean.EndToEnd.Selection.writes_instantiate",
            "VLean.EndToEnd.Selection.not_writes_type",
            "VLean.EndToEnd.Selection.infoLiteral_of_match",
        ],
        "Proof.EndToEnd.Selection.Nested.Auxiliary": [
            "VLean.EndToEnd.Selection.transfer_auxRules",
            "VLean.EndToEnd.Selection.transfer_fresh",
        ],
        "Proof.EndToEnd.Selection.Nested.Certificate": [
            "VLean.EndToEnd.Selection.Nested.transfer_certificate",
        ],
        "Proof.EndToEnd.Selection.Nested.ClassRead": [
            "VLean.EndToEnd.Selection.Nested.Fits.openPis",
            "VLean.EndToEnd.Selection.Nested.classRead_move",
            "VLean.EndToEnd.Selection.Nested.classRead_fits",
            "VLean.EndToEnd.Selection.Nested.classKeyCanon_fits",
        ],
        "Proof.EndToEnd.Selection.Nested.Classes": [
            "VLean.EndToEnd.Selection.Nested.Moves.ctors",
            "VLean.EndToEnd.Selection.Nested.Moves.params",
            "VLean.EndToEnd.Selection.Nested.Moves.keys",
            "VLean.EndToEnd.Selection.Nested.Moves.major",
            "VLean.EndToEnd.Selection.Nested.Moves.major_mem",
            "VLean.EndToEnd.Selection.Nested.Moves.class_data",
            "VLean.EndToEnd.Selection.Nested.Moves.rows",
        ],
        "Proof.EndToEnd.Selection.Nested.Compare": [
            "VLean.EndToEnd.Selection.Nested.Fits.inst",
            "VLean.EndToEnd.Selection.Nested.Fits.levels",
            "VLean.EndToEnd.Selection.Nested.Fits.bulk",
            "VLean.EndToEnd.Selection.Nested.head_move",
            "VLean.EndToEnd.Selection.Nested.normal_move",
            "VLean.EndToEnd.Selection.Nested.compare_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Declared": [
            "VLean.EndToEnd.Selection.Nested.Moves.ctor_mem",
            "VLean.EndToEnd.Selection.Nested.Moves.gen_formers",
            "VLean.EndToEnd.Selection.Nested.Moves.gen_ctors",
        ],
        "Proof.EndToEnd.Selection.Nested.Emission": [
            "VLean.EndToEnd.Selection.Nested.Moves.rules_view",
            "VLean.EndToEnd.Selection.Nested.Moves.generatedTypes",
            "VLean.EndToEnd.Selection.Nested.Moves.generatedRules",
            "VLean.EndToEnd.Selection.Nested.Moves.streamTypes",
            "VLean.EndToEnd.Selection.Nested.Moves.streamRules",
        ],
        "Proof.EndToEnd.Selection.Nested.Extensions": [
            "VLean.EndToEnd.Selection.Nested.ViewMoves.push",
            "VLean.EndToEnd.Selection.Nested.ViewMoves.extend",
            "VLean.EndToEnd.Selection.Nested.ViewMoves.formers",
            "VLean.EndToEnd.Selection.Nested.ViewMoves.ctors",
            "VLean.EndToEnd.Selection.Nested.ViewMoves.rules",
        ],
        "Proof.EndToEnd.Selection.Nested.Generated": [
            "VLean.EndToEnd.Selection.Nested.Generated.getD_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.binder_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.binders_fit",
            "VLean.EndToEnd.Selection.Nested.Generated.append_fit",
            "VLean.EndToEnd.Selection.Nested.Generated.single_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.lams_fit",
            "VLean.EndToEnd.Selection.Nested.Generated.doms_fit",
            "VLean.EndToEnd.Selection.Nested.Generated.mapM_all",
            "VLean.EndToEnd.Selection.Nested.Generated.filterMapM_all",
            "VLean.EndToEnd.Selection.Nested.Generated.slotVar_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.motVar_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.args_fit",
            "VLean.EndToEnd.Selection.Nested.Generated.openMajor_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.motiveTy_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.ihParts_fit",
            "VLean.EndToEnd.Selection.Nested.Generated.minorTy_fits",
            "VLean.EndToEnd.Selection.Nested.Generated.classes_length",
            "VLean.EndToEnd.Selection.Nested.Generated.countP_range",
            "VLean.EndToEnd.Selection.Nested.Generated.ordinal_lt",
            "VLean.EndToEnd.Selection.Nested.generated_prefix_fits",
            "VLean.EndToEnd.Selection.Nested.GenFits.withPrefix",
            "VLean.EndToEnd.Selection.Nested.generated_rec_fits",
            "VLean.EndToEnd.Selection.Nested.generated_rule_fits",
        ],
        "Proof.EndToEnd.Selection.Nested.Generated.Bounds": [
            "VLean.EndToEnd.Selection.Nested.Generated.mapM_length",
            "VLean.EndToEnd.Selection.Nested.Generated.recCls_lt",
            "VLean.EndToEnd.Selection.Nested.Generated.generator_bounds",
        ],
        "Proof.EndToEnd.Selection.Nested.Generator": [
            "VLean.EndToEnd.Selection.Nested.fenv_find",
            "VLean.EndToEnd.Selection.Nested.targetCtors_agree",
            "VLean.EndToEnd.Selection.Nested.targetCtors_stored",
            "VLean.EndToEnd.Selection.Nested.pubMajor_ind",
            "VLean.EndToEnd.Selection.Nested.classKey_ind",
            "VLean.EndToEnd.Selection.Nested.pubMajors_agree",
            "VLean.EndToEnd.Selection.Nested.pubMajors_kept",
            "VLean.EndToEnd.Selection.Nested.generator_move",
            "VLean.EndToEnd.Selection.Nested.major_move",
            "VLean.EndToEnd.Selection.Nested.major_fits",
        ],
        "Proof.EndToEnd.Selection.Nested.Infer": [
            "VLean.EndToEnd.Selection.Nested.Fits.abs",
            "VLean.EndToEnd.Selection.Nested.infer_move",
            "VLean.EndToEnd.Selection.Nested.spine_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Iota": [
            "VLean.EndToEnd.Selection.Nested.scope_available",
            "VLean.EndToEnd.Selection.Nested.scope_encode",
            "VLean.EndToEnd.Selection.Nested.roles_move",
            "VLean.EndToEnd.Selection.Nested.iota_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Iota.Annotations": [
            "VLean.EndToEnd.Selection.Nested.Fits.mono",
            "VLean.EndToEnd.Selection.Nested.Fits.lift",
            "VLean.EndToEnd.Selection.Nested.Fits.instLift",
            "VLean.EndToEnd.Selection.Nested.Fits.strip",
            "VLean.EndToEnd.Selection.Nested.Fits.plainFields",
            "VLean.EndToEnd.Selection.Nested.annotation_move",
            "VLean.EndToEnd.Selection.Nested.annotationList_move",
            "VLean.EndToEnd.Selection.Nested.iotaRelation_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Literals": [
            "VLean.EndToEnd.Selection.Nested.same_slot",
            "VLean.EndToEnd.Selection.Nested.nat_slots_move",
            "VLean.EndToEnd.Selection.Nested.literal_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Literals.Constructors": [
            "VLean.EndToEnd.Selection.Nested.ctor_in_history",
            "VLean.EndToEnd.Selection.Nested.ctors_of_nat",
        ],
        "Proof.EndToEnd.Selection.Nested.Names": [
            "VLean.EndToEnd.Selection.Nested.name_slot",
            "VLean.EndToEnd.Selection.Nested.name_nat",
            "VLean.EndToEnd.Selection.Nested.name_string",
            "VLean.EndToEnd.Selection.Nested.fits_encode",
        ],
        "Proof.EndToEnd.Selection.Nested.OwnRow": [
            "VLean.EndToEnd.Selection.Nested.Moves.own_row",
            "VLean.EndToEnd.Selection.Nested.Moves.outputs",
        ],
        "Proof.EndToEnd.Selection.Nested.OwnRow.Keys": [
            "VLean.EndToEnd.Selection.Nested.OwnRow.matches_key",
            "VLean.EndToEnd.Selection.Nested.OwnRow.seed_bounds",
        ],
        "Proof.EndToEnd.Selection.Nested.OwnRow.Walk": [
            "VLean.EndToEnd.Selection.Nested.OwnRow.of_major",
        ],
        "Proof.EndToEnd.Selection.Nested.Projections": [
            "VLean.EndToEnd.Selection.Nested.Reads.of_inst",
            "VLean.EndToEnd.Selection.Nested.Reads.lift",
            "VLean.EndToEnd.Selection.Nested.Reads.instLift",
            "VLean.EndToEnd.Selection.Nested.Fits.reads",
            "VLean.EndToEnd.Selection.Nested.resolves_move",
            "VLean.EndToEnd.Selection.Nested.rule_binders_move",
            "VLean.EndToEnd.Selection.Nested.projections_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Replacement": [
            "VLean.EndToEnd.Selection.Nested.Replacement.ctor_spec",
            "VLean.EndToEnd.Selection.Nested.Replacement.input_ctors",
            "VLean.EndToEnd.Selection.Nested.Replacement.input_agree",
            "VLean.EndToEnd.Selection.Nested.Replacement.input_prefix",
            "VLean.EndToEnd.Selection.Nested.Replacement.input_fits",
            "VLean.EndToEnd.Selection.Nested.Replacement.generator_params",
            "VLean.EndToEnd.Selection.Nested.Replacement.recOf_mem",
            "VLean.EndToEnd.Selection.Nested.Moves.gen_params",
            "VLean.EndToEnd.Selection.Nested.Moves.gen_classes",
            "VLean.EndToEnd.Selection.Nested.Moves.calls",
            "VLean.EndToEnd.Selection.Nested.Moves.generated_fits",
        ],
        "Proof.EndToEnd.Selection.Nested.Root": [
            "VLean.EndToEnd.Selection.Nested.Walk.holes_fit",
            "VLean.EndToEnd.Selection.Nested.Walk.seed_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.site_same",
            "VLean.EndToEnd.Selection.Nested.Walk.sites_move",
            "VLean.EndToEnd.Selection.Nested.Moves.holes",
            "VLean.EndToEnd.Selection.Nested.Moves.root",
            "VLean.EndToEnd.Selection.Nested.Moves.seeds",
            "VLean.EndToEnd.Selection.Nested.Moves.rootSites",
        ],
        "Proof.EndToEnd.Selection.Nested.Rows": [
            "VLean.EndToEnd.Selection.Nested.Fits.replace",
            "VLean.EndToEnd.Selection.Nested.Fits.targetAbs",
            "VLean.EndToEnd.Selection.Nested.targetHoles_fits",
            "VLean.EndToEnd.Selection.Nested.canonLeaf_fits",
            "VLean.EndToEnd.Selection.Nested.keyMatch_iff",
            "VLean.EndToEnd.Selection.Nested.keyApart_move",
            "VLean.EndToEnd.Selection.Nested.row_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Rows.Apart": [
            "VLean.EndToEnd.Selection.Nested.Fits.head",
            "VLean.EndToEnd.Selection.Nested.Fits.args",
            "VLean.EndToEnd.Selection.Nested.apart_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Shape": [
            "VLean.EndToEnd.Selection.Nested.block_fits",
            "VLean.EndToEnd.Selection.Nested.BlockFits.members",
            "VLean.EndToEnd.Selection.Nested.BlockFits.recs",
            "VLean.EndToEnd.Selection.Nested.BlockFits.formers",
            "VLean.EndToEnd.Selection.Nested.BlockFits.ctors",
        ],
        "Proof.EndToEnd.Selection.Nested.Stages": [
            "VLean.EndToEnd.Selection.Nested.before_move",
            "VLean.EndToEnd.Selection.Nested.roles_same",
            "VLean.EndToEnd.Selection.Nested.StageMoves.withTypes",
            "VLean.EndToEnd.Selection.Nested.StageMoves.auxTypes",
            "VLean.EndToEnd.Selection.Nested.StageMoves.formers",
            "VLean.EndToEnd.Selection.Nested.StageMoves.ctors",
            "VLean.EndToEnd.Selection.Nested.StageMoves.rules",
        ],
        "Proof.EndToEnd.Selection.Nested.Stored": [
            "VLean.EndToEnd.Selection.Nested.safe_type",
            "VLean.EndToEnd.Selection.Nested.safe_value",
        ],
        "Proof.EndToEnd.Selection.Nested.Stream": [
            "VLean.EndToEnd.Selection.Nested.Fits.fvarType",
            "VLean.EndToEnd.Selection.Nested.stream_move",
            "VLean.EndToEnd.Selection.Nested.recType_move",
            "VLean.EndToEnd.Selection.Nested.rule_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Typing": [
            "VLean.EndToEnd.Selection.Nested.pins_move",
            "VLean.EndToEnd.Selection.Nested.Moves.formersTyped",
            "VLean.EndToEnd.Selection.Nested.Moves.indices",
            "VLean.EndToEnd.Selection.Nested.Moves.ctorsTyped",
            "VLean.EndToEnd.Selection.Nested.Moves.classRead",
            "VLean.EndToEnd.Selection.Nested.Moves.classes",
            "VLean.EndToEnd.Selection.Nested.Moves.generated",
            "VLean.EndToEnd.Selection.Nested.Moves.streamTyped",
        ],
        "Proof.EndToEnd.Selection.Nested.View": [
            "VLean.EndToEnd.Selection.Nested.source_view",
            "VLean.EndToEnd.Selection.Nested.source_group",
        ],
        "Proof.EndToEnd.Selection.Nested.Walk": [
            "VLean.EndToEnd.Selection.Nested.Walk.stack_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.walk_move",
            "VLean.EndToEnd.Selection.Nested.Walk.sort_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.fields_move",
            "VLean.EndToEnd.Selection.Nested.Walk.ctor_move",
            "VLean.EndToEnd.Selection.Nested.Walk.tele_move",
            "VLean.EndToEnd.Selection.Nested.Walk.ctx_moves",
            "VLean.EndToEnd.Selection.Nested.root_move",
            "VLean.EndToEnd.Selection.Nested.seed_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Walk.Lookups": [
            "VLean.EndToEnd.Selection.Nested.Walk.image_same",
            "VLean.EndToEnd.Selection.Nested.Walk.row_same",
            "VLean.EndToEnd.Selection.Nested.Walk.entry_type",
            "VLean.EndToEnd.Selection.Nested.Walk.filterMap_same",
            "VLean.EndToEnd.Selection.Nested.Walk.container_same",
            "VLean.EndToEnd.Selection.Nested.Walk.container_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.groupCtors_same",
            "VLean.EndToEnd.Selection.Nested.Walk.groupCtors_fit",
            "VLean.EndToEnd.Selection.Nested.Walk.block_same",
            "VLean.EndToEnd.Selection.Nested.Walk.mates_same",
            "VLean.EndToEnd.Selection.Nested.Walk.mates_kept",
            "VLean.EndToEnd.Selection.Nested.Walk.inst_move",
            "VLean.EndToEnd.Selection.Nested.Walk.key_move",
        ],
        "Proof.EndToEnd.Selection.Nested.Walk.Terms": [
            "VLean.EndToEnd.Selection.Nested.Walk.head_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.args_fit",
            "VLean.EndToEnd.Selection.Nested.Walk.apps_fit",
            "VLean.EndToEnd.Selection.Nested.Walk.replace_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.close_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.pis_fit",
            "VLean.EndToEnd.Selection.Nested.Walk.hole_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.abstract_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.crest_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.image_fits",
            "VLean.EndToEnd.Selection.Nested.Walk.row_fits",
        ],
        "Proof.EndToEnd.Solution": [
            "VLean.EndToEnd.StaticChecks.production_eq",
            "VLean.EndToEnd.production_of_validated",
            "VLean.EndToEnd.production_soundness",
        ],
        "Proof.K.Load.Key": [
            "VLean.K.Loaded.decodeCircuit_eq",
        ],
        "Proof.K.Load.Index": [
            "VLean.K.Loaded.indexed",
        ],
        "Proof.EndToEnd.Static.Decoded": [
            "VLean.EndToEnd.StaticChecks.Checked.covers",
            "VLean.EndToEnd.StaticChecks.Checked.counts",
            "VLean.EndToEnd.StaticChecks.Checked.decoded",
        ],
        e2e_solution: [
            "VLean.EndToEnd.StaticChecks.validated",
            "VLean.EndToEnd.production_sound_sum",
        ],
        "Proof.EndToEnd.Selection.Nested": [
            "VLean.EndToEnd.Selection.nested_replay",
        ],
        "Proof.EndToEnd.Selection.Nested.Funding": [
            "VLean.EndToEnd.Selection.Nested.nat_funded",
            "VLean.EndToEnd.Selection.Nested.string_funded",
        ],
        "Proof.EndToEnd.Selection.Nested.LiteralRows": [
            "VLean.EndToEnd.Selection.Nested.literal_rows",
            "VLean.EndToEnd.Selection.Nested.replay_of_literal_rows",
        ],
        "Proof.EndToEnd.Selection.Nested.Paid": [
            "VLean.EndToEnd.Selection.Nested.safe_of_requests",
        ],
        "Proof.EndToEnd.Selection.Nested.Paid.Infer": [
            "VLean.EndToEnd.Selection.Nested.Paid.lits_of_instantiate1",
            "VLean.EndToEnd.Selection.Nested.Paid.lits_of_instantiateList",
            "VLean.EndToEnd.Selection.Nested.Paid.safe_of_lits",
            "VLean.EndToEnd.Selection.Nested.Paid.safe_of_subst",
            "VLean.EndToEnd.Selection.Nested.Paid.infer_step",
            "VLean.EndToEnd.Selection.Nested.Paid.lams_step",
            "VLean.EndToEnd.Selection.Nested.Paid.lits_atHeight",
            "VLean.EndToEnd.Selection.Nested.Paid.safe_of_infer",
        ],
        "Proof.EndToEnd.Selection.Nested.PinTypes": [
            "VLean.EndToEnd.Selection.Nested.final_before",
            "VLean.EndToEnd.Selection.Nested.Funded.typed",
            "VLean.EndToEnd.Selection.Nested.selected_pins",
            "VLean.EndToEnd.Selection.Nested.nat_paid",
            "VLean.EndToEnd.Selection.Nested.string_paid",
        ],
        "Proof.EndToEnd.Selection.Nested.Retention": [
            "VLean.EndToEnd.Selection.Nested.ofList_dependencies",
            "VLean.EndToEnd.Selection.Nested.nat_paid_iff_present",
            "VLean.EndToEnd.Selection.Nested.string_paid_iff_present",
            "VLean.EndToEnd.Selection.Nested.replay_of_conversions",
        ],
        "Proof.EndToEnd.Selection.Nested.Replay": [
            "VLean.EndToEnd.Selection.Nested.nested_cut",
            "VLean.EndToEnd.Selection.Nested.replay_of_safe",
        ],
        "Proof.K.SetupLogged": [
            "VLean.K.setupParams_logged_of_mem_support",
            "VLean.K.setupParams_header80_zero_of_mem_support",
            "VLean.K.setupParams_header80_one_of_mem_support",
            "VLean.K.setupParams_header81_of_mem_support",
            "VLean.K.setupParams_header85_of_mem_support",
            "VLean.K.setupParams_header86_of_mem_support",
        ],
        "Proof.K.ImportRouting": [
            "VLean.K.import_cores_of_checked",
        ],
        "Proof.K.Imports.Air": [
            "VLean.K.importsAir_of_matches",
        ],
        "Proof.K.Imports": [
            "VLean.K.imports_of_evaluate",
            "VLean.K.imports_of_checked",
            "VLean.K.ImportsEnumeration.exact_cores",
            "VLean.K.ImportsEnumeration.requests_of_imports",
        ],
        "Proof.K.Exports.Inventory": [
            "VLean.K.Exports.inventory",
        ],
        "Proof.K.Exports.Setup": [
            "VLean.K.Exports.SetupLogged.of_signedParams",
        ],
        "Proof.K.Exports": [
            "VLean.K.Exports.treeBalanced_of_boundary",
            "VLean.K.Exports.exports_public_value",
            "VLean.K.Exports.export_request",
        ],
        "Proof.K.Bounds": [
            "VLean.K.Generated.event_bound_of_layout",
            "VLean.K.Generated.event_bound",
        ],
        "Proof.K.Compression.Counts": [
            "VLean.K.Compression.countBit_sound",
            "VLean.K.Generated.decodeCheckedKernel_iff",
        ],
        "Proof.K.Compression": [
            "VLean.K.Compression.local_count_bit",
            "VLean.K.Compression.request_in_final_log",
            "VLean.K.Compression.call_of_request",
        ],
        "Proof.K.Bounds.Match": [
            "VLean.Swirl.Balanced.match_send_suffix",
        ],
        "Proof.K.Bounds.Height": [
            "VLean.Swirl.evaluate_length_add_unmodeled_charges_lt",
        ],
        "Proof.L.Batch": [
            "VLean.L.Imports.unique",
        ],
        "Proof.L.Link": [
            "VLean.L.ExportImage.opens",
            "VLean.L.link_holds",
        ],
        "Proof.L.Routing": [
            "VLean.L.routing",
        ],
        "Proof.L.Key": [
            "VLean.L.air0_consistency_preHash",
        ],
        "Proof.L.Statement": [
            "VLean.L.authenticated_preHash",
            "VLean.L.statement_links",
        ],
        "Proof.L.Imports": [
            "VLean.L.import_stream_sound",
        ],
        "Proof.L.Exports": [
            "VLean.L.export_tree_sound",
        ],
        "Proof.L.Solution": [
            "VLean.L.circuit_sound",
        ],
        "Proof.L.Execution": [
            "VLean.L.accepted_of_recursiveChecked",
            "VLean.L.soundness_of_recursiveChecked",
        ],
        "Proof.EndToEnd.Verification": [
            "VLean.EndToEnd.bad_log_iff",
            "VLean.EndToEnd.verify_of_mem_support",
        ],
        "Proof.J.Key": [
            "VLean.J.rootProfile_iff",
            "VLean.J.key_sound",
        ],
        "Proof.J.KeyExamples": [
            "VLean.J.key_accepts",
        ],
        "Proof.J.Routing": [
            "VLean.J.routing",
        ],
        "Proof.J.Solution": [
            "VLean.J.circuit_sound",
            "VLean.J.soundness",
        ],
        "Proof.J.Examples": [
            "VLean.J.Examples.accepted_unary",
            "VLean.J.Examples.accepted_binary",
        ],
        "Proof.J0.Solution": [
            "VLean.J0.verifier_lookups",
            "VLean.J0.public_values",
            "VLean.J0.circuit_sound",
            "VLean.J0.soundness",
            "VLean.J0.accepted_replace",
            "VLean.J0.accepted_replace2",
            "VLean.J0.accepted_rearrange",
            "VLean.J0.accepted_opening",
        ],
        "Proof.J0.Game": [
            "VLean.J0.Encoding.mem_logOf",
            "VLean.J0.Encoding.bad_logOf_iff",
            "VLean.J0.Encoding.soundness_game",
        ],
        "Proof.J0.Encoding.Lemmas": [
            "VLean.J0.Encoding.unpack_length",
            "VLean.J0.Encoding.pack_unpack",
            "VLean.J0.Encoding.unpack_pack",
            "VLean.J0.Encoding.unpackRoots_sized",
            "VLean.J0.Encoding.pack_unpackRoots",
            "VLean.J0.Encoding.unpack_packRoots",
            "VLean.J0.Encoding.link_events",
            "VLean.J0.Encoding.call_sizes",
            "VLean.J0.Encoding.call_raw",
        ],
        "Proof.Families.NestedTelescope": [
            "VLean.Core.Families.Nested.PublicCheck.reverseSubs_eq_reverse",
            "VLean.Core.Families.Nested.PublicCheck.instantiateList_bvar_reverseSubs",
            "VLean.Core.Families.Nested.PublicCheck.closeAt_lams",
            "VLean.Core.Families.Nested.PublicCheck.closeAt_tele",
            "VLean.Core.Families.Nested.PublicCheck.inferLams",
            "VLean.Core.Families.Nested.PublicCheck.abstractRange_skip",
            "VLean.Core.Families.Nested.PublicCheck.abstractPrefix_eq_range",
        ],
        "Proof.Families.NestedOccurrenceBounds": [
            "VLean.Core.Families.Nested.PublicCheck.encodeLevelsDefined",
            "VLean.Core.Families.Nested.PublicCheck.encodeLooseBVarsBounded",
            "VLean.Core.Families.Nested.PublicCheck.encodeHasFvarFalse",
            "VLean.Core.Families.Nested.PublicCheck.encodeFvarRange",
        ],
        "Proof.ArithmeticCertificate.Witnesses": [
            "VLean.TermAdmission.soundnessCertified",
            "VLean.TermAdmission.soundnessCertifiedStandard",
            "VLean.TermAdmission.reservedNatDivWitness",
            "VLean.TermAdmission.reservedNatModWitness",
            "VLean.TermAdmission.reservedNatShiftRightWitness",
            "VLean.TermAdmission.reservedNatGcdWitness",
            "VLean.TermAdmission.reservedNatLandWitness",
            "VLean.TermAdmission.reservedNatLorWitness",
            "VLean.TermAdmission.reservedNatXorWitness",
        ],
        "Proof.ArithmeticStandardWitness.Witness": [
            "VLean.TermAdmission.reservedNatDivStandardWitness",
        ],
        "Proof.CoreLocality.Theorems": [
            "VLean.CoreSoundness.baseLocality",
            "VLean.CoreSoundness.coreLocality",
            "VLean.CoreSoundness.pinLocality",
            "VLean.CoreSoundness.localityWitness",
            "VLean.CoreSoundness.literalLocalityCounterexample",
            "VLean.CoreSoundness.pinLocalityWitness",
            "VLean.CoreSoundness.recursorLocalityWitness",
        ],
        "Proof.Families.NestedDiscoveryControls": [
            "VLean.FamilySoundness.NestedDiscoveryControls.direct_literal",
            "VLean.FamilySoundness.NestedDiscoveryControls.beta_hidden",
            "VLean.FamilySoundness.NestedDiscoveryControls.zeta_hidden",
            "VLean.FamilySoundness.NestedDiscoveryControls.delta_hidden",
            "VLean.FamilySoundness.NestedDiscoveryControls.letIdentity_literal",
            "VLean.FamilySoundness.NestedDiscoveryControls.letIdentityOpaque_hidden",
        ],
        "Proof.Families.NestedLayersAdmission": [
            "VLean.FamilySoundness.NestedLayers.layersAdmitted",
        ],
        "Proof.Families.NestedRejectionHidden": [
            "VLean.FamilySoundness.NestedRejection.betaHiddenRejected",
            "VLean.FamilySoundness.NestedRejection.letHiddenRejected",
            "VLean.FamilySoundness.NestedRejection.deltaHiddenRejected",
        ],
        "Proof.Families.NestedRejectionPriors": [
            "VLean.FamilySoundness.NestedRejection.listPrior_admitted",
            "VLean.FamilySoundness.NestedRejection.aliasPrior_admitted",
        ],
        "Proof.Families.NestedRejectionWNat": [
            "VLean.FamilySoundness.NestedRejection.wNatRejected",
        ],
        "Proof.Families.NestedRejectionWNatPrior": [
            "VLean.FamilySoundness.NestedRejection.wnatPrior_admitted",
        ],
        "Proof.Families.SwitchedTelescopes": [
            "VLean.Core.Families.Opens.toWith",
            "VLean.Core.Families.OpensWith.toOpens",
        ],
        "Proof.FamilySoundness.Witnesses": [
            "VLean.FamilySoundness.indexedWitness",
            "VLean.FamilySoundness.emptyWitness",
            "VLean.FamilySoundness.directEnumerationWitness",
            "VLean.FamilySoundness.directRecursiveWitness",
            "VLean.FamilySoundness.recursiveListWitness",
            "VLean.FamilySoundness.recursiveFunctionFieldWitness",
            "VLean.FamilySoundness.mutualCertificateWitness",
            "VLean.FamilySoundness.mutualPropWitness",
        ],
        "Proof.NestedAdmission.Witnesses": [
            "VLean.TermAdmission.nestedRoseWitness",
            "VLean.TermAdmission.nestedRosePublicCertificate",
            "VLean.TermAdmission.nestedNatRejected",
            "VLean.TermAdmission.nestedRoseCoveredModel",
            "VLean.TermAdmission.nestedMutualCoveredModel",
            "VLean.TermAdmission.nestedThroughNestedCoveredModel",
            "VLean.TermAdmission.autoParamOrdinaryFamilyCoveredModel",
        ],
        "Proof.StringCertificate.Witnesses": [
            "VLean.TermAdmission.soundnessStrings",
            "VLean.TermAdmission.soundnessStringsStandard",
            "VLean.TermAdmission.reservedCharWitness",
            "VLean.TermAdmission.reservedStringLiteralWitness",
        ],
        "Proof.StringStandardWitness.Witness": [
            "VLean.TermAdmission.reservedStringStandardWitness",
        ],
        "Proof.TermAdmission.CertificateAcceptancePrefix": [
            "VLean.TermAdmission.StringCertificate.acceptedArithmetic",
        ],
        "Proof.TermAdmission.CharStandard": [
            "VLean.TermAdmission.CharStandard.witness",
        ],
        "Proof.TermAdmission.ClassicalChoiceWitness": [
            "VLean.TermAdmission.allStandardAxiomsWitness",
        ],
        "Proof.TermAdmission.CoverageTotality": [
            "VLean.TermAdmission.admits_stringCovered",
        ],
        "Proof.TermAdmission.EnumerationElimination": [
            "VLean.TermAdmission.familyEliminationWitness",
            "VLean.TermAdmission.familyAxiomWitness",
        ],
        "Proof.TermAdmission.FalseWitness": [
            "VLean.TermAdmission.coveredNoFalseType",
            "VLean.TermAdmission.falseDeclarationWitness",
        ],
        "Proof.TermAdmission.IndexedExample": [
            "VLean.TermAdmission.indexedFamilyWitness",
        ],
        "Proof.TermAdmission.LegacySoundness": [
            "VLean.TermAdmission.internalSoundness",
        ],
        "Proof.TermAdmission.NatDivisionStandard": [
            "VLean.TermAdmission.NatDivisionStandard.exportedTheoremBodies",
        ],
        "Proof.TermAdmission.OpaqueWitness": [
            "VLean.TermAdmission.OpaqueWitness.opaqueWitness",
        ],
        "Proof.TermAdmission.PropFamily": [
            "VLean.TermAdmission.propFamilyWitness",
        ],
        "Proof.TermAdmission.PublicIotaWitness": [
            "VLean.TermAdmission.PublicIotaWitness.publicIotaWitness",
        ],
        "Proof.TermAdmission.PublicModelWitnesses": [
            "VLean.TermAdmission.mutualFamilyWitness",
        ],
        "Proof.TermAdmission.PublicSoundnessBridge": [
            "VLean.TermAdmission.coveredSoundness",
            "VLean.TermAdmission.coveredSoundnessStandard",
            "VLean.TermAdmission.noUniversalType",
        ],
        "Proof.TermAdmission.ReservedEquality": [
            "VLean.TermAdmission.reservedEqWitness",
        ],
        "Proof.TermAdmission.ReservedNatural": [
            "VLean.TermAdmission.reservedNatWitness",
        ],
        "Proof.TermAdmission.StringRealStandard": [
            "VLean.TermAdmission.StringRealStandard.exportedTheoremBodies",
        ],
        "Proof.TermAdmission.Witnesses": [
            "VLean.TermAdmission.dependentAxiomsModelWitness",
            "VLean.TermAdmission.universalAxiomCounterexample",
            "VLean.TermAdmission.quotientSoundWitness",
            "VLean.TermAdmission.protectedPointWitness",
            "VLean.TermAdmission.quotientWitness",
            "VLean.TermAdmission.quotientLiftHistoryWitness",
            "VLean.TermAdmission.familyWitness",
            "VLean.TermAdmission.reservedBoolWitness",
            "VLean.TermAdmission.reservedEqEliminationWitness",
            "VLean.TermAdmission.reservedEqKWitness",
            "VLean.TermAdmission.reservedBoolEliminationWitness",
            "VLean.TermAdmission.reservedBoolBothArmsWitness",
            "VLean.TermAdmission.userRecursiveEliminationWitness",
            "VLean.TermAdmission.mixedDirectRecursiveWitness",
            "VLean.TermAdmission.userListEliminationWitness",
            "VLean.TermAdmission.functionFieldEliminationWitness",
            "VLean.TermAdmission.userRecursiveIndexedWitness",
            "VLean.TermAdmission.reservedListWitness",
            "VLean.TermAdmission.reservedNatAddWitness",
            "VLean.TermAdmission.reservedNatBleWitness",
            "VLean.TermAdmission.reservedNatBeqWitness",
            "VLean.TermAdmission.reservedNatMulWitness",
            "VLean.TermAdmission.reservedNatPowWitness",
            "VLean.TermAdmission.reservedNatSubWitness",
            "VLean.TermAdmission.reservedNatShiftLeftWitness",
            "VLean.TermAdmission.reservedNatLiteralWitness",
            "VLean.TermAdmission.nonLiteralSuccessorIotaWitness",
            "VLean.TermAdmission.naturalAxiomWitness",
            "VLean.TermAdmission.recursivePropLargeEliminationWitness",
            "VLean.TermAdmission.binaryTreeEliminationWitness",
        ],
    }
    for module, names in extra.items():
        theorems[module] = theorems.get(module, []) + names
    listed = [name for names in theorems.values() for name in names]
    require(len(listed) == len(set(listed)), "A theorem is listed twice in the proof-side check")
    imports = "\n".join(f"import {module}" for module in theorems)
    # Keep each generated declaration small enough for Lean's code generator.
    # The modules are imported once and each group runs the same checks.
    checks = [f"({json.dumps(module)}, #[{', '.join(map(json.dumps, names))}])"
              for module, names in theorems.items()]
    script = f"import Lean\n{imports}\n\n" + """
open Lean Elab Command

-- Check the result type independently, then run the loader on the actual export.
-- Failure to return a certified system must fail the build.
open VLean.EndToEnd in
example : Option { sys : System // production = some sys ∧ Soundness.{0} sys } :=
  certifiedProduction
open VLean.EndToEnd in
example : StaticChecks.load.isSome = true → ∃ sys, production = some sys ∧ Soundness.{0} sys :=
  production_of_validated
universe u
open VLean.EndToEnd in
example : StaticChecks.load.isSome = true := StaticChecks.validated
open scoped ENNReal in
open VLean.EndToEnd in
example :
    ∃ sys, production = some sys ∧
      ∀ (V : Type u) [ConLeche.SetTheory V] (a : Prover) (q : Nat),
        letI : MeasurableSpace (Option Claim) := ⊤
        𝒟[game sys a q] {result | ∃ c, result = some c ∧ ¬ HasModel V c} ≤ (q : ℝ≥0∞) / 2 ^ 124 :=
  production_sound.{u}
open VLean.EndToEnd in
example : ∃ sys, production = some sys ∧ Soundness.{u} sys := production_sound_sum.{u}
#guard VLean.EndToEnd.certifiedProduction.{0}.isSome

run_cmd do
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  for name in [``VLean.EndToEnd.StaticChecks.load, ``VLean.EndToEnd.certifiedProduction] do
    let unexpected := (← collectAxioms name).filter (fun ax => !allowed.contains ax)
    unless unexpected.isEmpty do
      throwError "{name} depends on unpermitted axioms {unexpected}"
"""
    for offset in range(0, len(checks), 64):
        script += """
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let checks : Array (String × Array String) := #[
""" + ",\n    ".join(checks[offset:offset + 64]) + """
  ]
  for (module, names) in checks do
    let some idx := env.getModuleIdx? module.toName
      | throwError "Missing proof module {module}"
    for theoremName in names do
      let name := theoremName.toName
      let some info := env.find? name | throwError "Missing proof theorem {name}"
      unless info.isTheorem && env.getModuleIdxFor? name == some idx do
        throwError "{name} is not a theorem declared by {module}"
      let unexpected := (← collectAxioms name).filter (fun ax => !allowed.contains ax)
      unless unexpected.isEmpty do
        throwError "{name} depends on unpermitted axioms {unexpected}"
"""
    script += 'run_cmd do liftIO (IO.println "Proof-side theorem checks passed")\n'
    # Build and inspect proof code with the same filesystem and network
    # isolation as the comparator. Only Lake's build area is writable.
    lake = toolchain / "bin/lake"
    sandbox = [os.environ.get("COMPARATOR_BWRAP", "bwrap"), "--ro-bind", "/", "/"]
    for path in ("/home", "/root", "/run", "/tmp", "/var"):
        sandbox += ["--tmpfs", path]
    sandbox += [
        "--dir", "/tmp/home", "--dev", "/dev", "--proc", "/proc", "--clearenv",
        "--ro-bind", toolchain, toolchain, "--ro-bind", root, root,
        "--bind", root / ".lake", root / ".lake",
        "--setenv", "PATH", f"{toolchain / 'bin'}:/usr/bin:/bin",
        "--setenv", "HOME", "/tmp/home", "--setenv", "LEAN_ABORT_ON_PANIC", "1",
        "--unshare-all", "--die-with-parent", "--new-session", "--chdir", root, "--",
    ]
    if not sandboxed:
        sandbox = []
    subprocess.run([*sandbox, lake, "build", *(f"+{module}:olean" for module in theorems)], check=True)
    result = subprocess.run([*sandbox, lake, "env", "lean", "--stdin"], text=True, input=script,
                            capture_output=True)
    if result.stdout:
        print(result.stdout, end="", flush=True)
    if result.stderr:
        print(result.stderr, end="", file=sys.stderr, flush=True)
    result.check_returncode()
    require(result.stdout == "Proof-side theorem checks passed\n", "Unexpected proof-side check output")
    check_checkout()


def elaborated_statements(module, names):
    # One Lean process per module: the challenge and the solution declare the same names.
    output = subprocess.check_output(["lake", "env", "lean", "--run", "/dev/stdin", module, *names],
                                     text=True, input="""
import Lean
open Lean
-- Binder names are not part of a statement; hygienic ones embed the module name.
partial def erase : Expr → Expr
  | .forallE _ t b bi => .forallE .anonymous (erase t) (erase b) bi
  | .lam _ t b bi => .lam .anonymous (erase t) (erase b) bi
  | .letE _ t v b nd => .letE .anonymous (erase t) (erase v) (erase b) nd
  | .app f a => .app (erase f) (erase a)
  | .mdata m e => .mdata m (erase e)
  | .proj s i e => .proj s i (erase e)
  | e => e
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := args.head!.toName
  let env ← importModules #[{module := mod}] {} (level := .private)
  let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"missing module {mod}"
  let mut out : Array Json := #[]
  for n in args.tail do
    let some info := env.find? n.toName | throw <| IO.userError s!"missing theorem {n}"
    unless info.isTheorem && env.getModuleIdxFor? n.toName == some idx do
      throw <| IO.userError s!"{n} is not a theorem declared by {mod}"
    out := out.push (Json.mkObj [("name", n), ("levels", toJson (info.levelParams.map toString)),
      ("type", toString (repr (erase info.type)))])
  IO.println (toJson out).compress
""")
    return json.loads(output)


if args.quick:
    if hosted_quick:
        # Build dependencies in parallel. Each of the two witness proofs and
        # the final key reductions can use several GiB on its own.
        subprocess.run(["lake", "build", "Proof.EndToEnd.Solution", "Proof.EndToEnd.Static.Decoded",
                        "Proof.Families.NestedRoseLiteralTyping"], check=True)
        subprocess.run(["lake", "build", e2e_solution, "Proof.J.Examples",
                        "Proof.Families.NestedRoseLiteralPass"], check=True,
                       env={**os.environ, "LEAN_NUM_THREADS": "1"})
    # A build also passes with `sorry`: the axiom check covers every solution theorem as well.
    subprocess.run(["lake", "build"], check=True)
    check_checkout()
    for path, cfg in configs.items():
        names = cfg["theorem_names"]
        require(elaborated_statements(cfg["challenge_module"], names) ==
                elaborated_statements(cfg["solution_module"], names),
                f"{path}: a solution statement differs from the challenge's")
    print("Solution statements equal the challenge statements", flush=True)
    check_proof_theorems({cfg["solution_module"]: cfg["theorem_names"] for cfg in configs.values()},
                         sandboxed=False)
else:
    if not args.proof_side:
        for path in configs:
            if args.challenge is None or path.stem == args.challenge:
                subprocess.run(["lake", "comparator", "--config", path], check=True)
                check_checkout()
    if args.challenge is None:
        check_proof_theorems({e2e_solution: e2e_theorems}, sandboxed=True)
