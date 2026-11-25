"""Recheck the publications in target/b4 against independently constructed consumer policies."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


EXPORT = Path("target/c3-native-init.ndjson")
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


def recheck(root):
    tools = root / "final-bin"
    out = root / "consumer"
    os.environ["RAYON_NUM_THREADS"] = "8"
    out.mkdir(exist_ok=True)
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
        "executables_sha256": {str(p): sha(p) for p in sorted(tools.iterdir())},
        "roots": roots, "checks": [],
    }
    for lib, theorems in CHECKS.items():
        directory = root / lib
        manifest = directory / "manifest.json"
        proof = directory / "final.proof"
        batches = json.loads(manifest.read_text())["batches"]
        for theorem in theorems:
            policy = {"root": roots[lib]["after"], "before": before.get(lib, []),
                      "theorem": name(theorem), "allowed_axioms": []}
            policy_file = out / f"{lib}-{theorem}.policy.json"
            opening_file = out / f"{lib}-{theorem}.opening.json"
            write(policy_file, policy)
            batch, entry = next((i, j) for i, xs in enumerate(batches)
                                for j, e in enumerate(xs) if e["name"] == theorem)
            opening = [str(tools / "vlean-plan"), "opening", str(manifest), str(batch), str(entry)]
            opening_file.write_bytes(subprocess.check_output(opening))
            verify = [str(tools / "vlean-verify")]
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
            write(out / "results.json", record)
            print(lib, theorem, flush=True)


def must_reject(root):
    """Check invalid policy or manifest inputs against the retained publication."""
    tools = root / "final-bin"
    out = root / "consumer"
    directory = out / "must-reject"
    directory.mkdir(parents=True, exist_ok=True)
    policy_file = out / f"mixed-{C}.policy.json"
    opening_file = out / f"mixed-{C}.opening.json"
    policy = json.loads(policy_file.read_text())
    original = root / "mixed" / "final.proof"
    results = []

    def reject(label, argv, expected):
        argv = list(map(str, argv))
        run = subprocess.run(argv, capture_output=True, text=True)
        if run.returncode == 0 or expected not in run.stderr:
            raise ValueError((label, run.returncode, run.stdout, run.stderr))
        results.append({"case": label, "argv": argv, "expected": expected,
                        "exit_status": run.returncode, "stderr": run.stderr.strip()})

    verifier = [tools / "vlean-verify"]
    reject("mixed publication without opt-in", verifier + [EXPORT, policy_file, opening_file, original],
           "theorem check rests on explicit assumptions")
    roots = json.loads((out / "results.json").read_text())["roots"]
    for key, value in [("root", roots["R0"]["after"]), ("before", node(["empty"], premise("And.right")))]:
        path = directory / f"wrong-{key}.json"
        write(path, {**policy, key: value})
        reject(f"wrong {key} in consumer policy",
               verifier + ["--allow-conditional", EXPORT, path, opening_file, original], "before or after root")

    for lib, field, expected in [("mixed", "library_base", "manifest after root"),
                                 ("combined", "after", "manifest after tree")]:
        manifest = json.loads((root / lib / "manifest.json").read_text())
        manifest[field] = ["empty"]
        path = directory / f"wrong-{field}.json"
        write(path, manifest)
        reject(f"invalid {field} tree", [tools / "vlean-plan", "opening", path, "0", "0"], expected)
    write(directory / "result.json", results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("target/b4"),
                        help="publication directory containing final-bin and the proof packages")
    parser.add_argument("--must-reject", action="store_true")
    args = parser.parse_args()
    if args.must_reject:
        must_reject(args.root)
    else:
        recheck(args.root)
