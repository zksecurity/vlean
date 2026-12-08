"""Measure the planned nested arm's unprotected-declared-name guard.

This checks names only, not the complete public certificate. The protected set
is evaluated from Spec.TermAdmission.Reserved, rather than copied here. Rust's
corresponding reserved-name/address gate is crates/vlean-circuit/src/store.rs,
lines 507-527. No export or source is changed.
"""

import argparse
import json
import subprocess
import tempfile
import time
from pathlib import Path


def protected_names(fv):
    with tempfile.TemporaryDirectory(prefix="nested-name-gate-", dir=fv / ".lake") as scratch:
        source = Path(scratch) / "ProtectedNames.lean"
        source.write_text(
            "import Spec.TermAdmission.Reserved\nimport Lean\n"
            "#eval IO.println (Lean.Json.arr ((VLean.Core.Admission.Reserved.protectedNames.map "
            "fun n => Lean.Json.str (toString n)).toArray)).compress\n"
        )
        run = subprocess.run(
            ["lake", "env", "lean", str(source)], cwd=fv, text=True,
            capture_output=True, timeout=120, check=True,
        )
        return set(json.loads(run.stdout))


def measure(inventory, destination):
    started = time.monotonic()
    fv = Path(__file__).resolve().parents[2]
    protected = protected_names(fv)
    info = json.loads(inventory.read_text())
    export = Path(info["source"])
    before = export.stat()
    if (before.st_size, before.st_mtime_ns) != (info["size"], info["source_mtime_ns"]):
        raise RuntimeError("export no longer matches the inventory")
    blocks = []
    wanted = set()
    with export.open("rb") as stream:
        for item in info["blocks"]:
            stream.seek(item["offset"])
            line = stream.readline()
            if len(line) != item["length"]:
                raise RuntimeError("inventory header span changed")
            raw = json.loads(line)["inductive"]
            ids = [row["name"] for kind in ("types", "ctors", "recs") for row in raw[kind]]
            wanted.update(ids)
            blocks.append({"members": item["names"], "ids": ids})
    names = {0: ""}
    remaining = set(wanted)
    last_progress = time.monotonic()
    with export.open("rb") as stream:
        for line in stream:
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                part = row.get("str", row.get("num"))
                prefix = names[part["pre"]]
                suffix = part["str"] if "str" in part else str(part["i"])
                names[row["in"]] = prefix + ("." if prefix else "") + suffix
                remaining.discard(row["in"])
                if not remaining:
                    break
            if time.monotonic() - last_progress >= 30:
                print(json.dumps({"unresolved_names": len(remaining)}), flush=True)
                last_progress = time.monotonic()
    if remaining:
        raise RuntimeError(f"missing {len(remaining)} declared names")
    results = []
    for block in blocks:
        declared = [names[i] for i in block["ids"]]
        collisions = sorted(set(declared) & protected)
        result = {"members": block["members"], "constants": len(declared), "protected": collisions,
                  "accepted": not collisions}
        print(json.dumps(result), flush=True)
        results.append(result)
    # Presentation control: a literal Nat original, plus a surplus UserList Nat
    # auxiliary. This exercises the name guard, not satisfiability of the full
    # relaxed certificate; the latter was checked by the design review.
    control = ["Nat", "Nat.zero", "Nat.succ", "Nat.rec", "Nat.rec_1"]
    control_collisions = sorted(set(control) & protected)
    if not control_collisions:
        raise RuntimeError("the protected Nat control was accepted")
    after = export.stat()
    if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
        raise RuntimeError("export changed during measurement")
    result = {"scope": "declared-name guard only; not the final certificate",
              "source": str(export), "blocks": results,
              "accepted": sum(b["accepted"] for b in results),
              "total": len(results), "protected_names": sorted(protected),
              "controls": [{"name": "Nat plus surplus UserList Nat", "declared": control,
                            "protected": control_collisions, "accepted": False,
                            "expected": "reject"}],
              "elapsed_seconds": time.monotonic() - started}
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("accepted", "total", "elapsed_seconds")}), flush=True)
    if result["accepted"] != result["total"]:
        raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    measure(args.inventory, args.destination)
