"""Recheck B4 publications against independently constructed consumer policies."""

import hashlib
import json
import os
from pathlib import Path
import subprocess


ROOT = Path("target/b4")
EXPORT = Path("target/c3-native-init.ndjson")
TOOLS = ROOT / "final-bin"
OUT = ROOT / "consumer"
GROUPS = [
    ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"],
    ["And", "And.intro", "And.rec"],
    ["False", "False.rec"],
    ["Iff", "Iff.intro", "Iff.rec"],
    ["Iff.mpr", "Iff.mp"],
]
C = "iff_iff_implies_and_implies"
CHECKS = {
    "R0": ["Iff.mp", "Iff.mpr"],
    "A": ["And.left"], "Alift": ["And.left"], "Aclosed": ["And.left"],
    "B": ["And.right"], "Blift": ["And.right"], "Bclosed": ["And.right"],
    "combined": ["Iff.mp", "And.left", "And.right"],
    "C": [C], "Clift": [C], "finalC": [C],
    "slot": ["And.left"], "duplicate": ["Iff.mp"], "stale": [C],
    "staleLift": [C], "dedup": ["And.right"], "oldClosed": [C],
    "newSlot": ["And.right"], "attached": [C], "reused": [C],
    "embedded": ["And.right"], "mixed": [C],
}


def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def name(text):
    return [{"str": component} for component in text.split(".")]


def premise(text):
    return [{"entry": {"declaration": name(text), "axioms": []}}]


def node(left, right):
    return left + right + ["branch"]


def canonical(groups):
    if len(groups) == 1:
        return groups[0]
    split = 1 << ((len(groups) - 1).bit_length() - 1)
    return node(canonical(groups[:split]), canonical(groups[split:]))


def main():
    os.environ["RAYON_NUM_THREADS"] = "8"
    OUT.mkdir(exist_ok=True)
    oracle = ["target/release/examples/b4_roots", str(EXPORT)]
    roots = json.loads(subprocess.check_output(oracle))
    r0 = canonical([canonical([premise(n) for n in group]) for group in GROUPS])
    a, b = premise("And.left"), premise("And.right")
    before = {
        **dict.fromkeys(["A", "Alift", "B", "Blift"], r0),
        **dict.fromkeys(["C", "Clift"], node(node(r0, b), a)),
        **dict.fromkeys(["stale", "staleLift"], node(node(r0, a), node(r0, b))),
        **dict.fromkeys(["embedded", "mixed"], node(["empty"], a)),
    }
    record = {
        "oracle_argv": oracle, "oracle_sha256": sha(Path(oracle[0])),
        "export_sha256": sha(EXPORT),
        "executables_sha256": {str(p): sha(p) for p in sorted(TOOLS.iterdir())},
        "roots": roots, "checks": [],
    }
    for lib, theorems in CHECKS.items():
        directory = ROOT / lib
        manifest = directory / "manifest.json"
        proof = directory / "final.proof"
        batches = json.loads(manifest.read_text())["batches"]
        for theorem in theorems:
            policy = {"root": roots[lib]["after"], "before": before.get(lib, []),
                      "theorem": name(theorem), "allowed_axioms": []}
            policy_file = OUT / f"{lib}-{theorem}.policy.json"
            opening_file = OUT / f"{lib}-{theorem}.opening.json"
            write(policy_file, policy)
            batch, entry = next((i, j) for i, xs in enumerate(batches)
                                for j, e in enumerate(xs) if e["name"] == theorem)
            opening = [str(TOOLS / "vlean-plan"), "opening", str(manifest), str(batch), str(entry)]
            opening_file.write_bytes(subprocess.check_output(opening))
            verify = [str(TOOLS / "vlean-verify")]
            if lib in before:
                verify.append("--allow-conditional")
            verify.extend(map(str, [EXPORT, policy_file, opening_file, proof]))
            result = subprocess.run(verify, check=True, capture_output=True, text=True)
            answer = json.loads(result.stdout)
            assert answer["root"] == roots[lib]["after"] and answer["before_root"] == roots[lib]["before"]
            assert answer["conditional"] == (lib in before) and answer["theorem"] == name(theorem)
            assert answer["theorem_assumption_index"] is None and answer["axiom_bound"] == []
            record["checks"].append({
                "publication": lib, "theorem": theorem, "opening_argv": opening, "verifier_argv": verify,
                "policy": policy, "manifest_sha256": sha(manifest), "proof_sha256": sha(proof),
                "opening_sha256": sha(opening_file), "verification": answer, "stderr": result.stderr.strip(),
            })
            write(OUT / "results.json", record)
            print(lib, theorem, flush=True)


if __name__ == "__main__":
    main()
