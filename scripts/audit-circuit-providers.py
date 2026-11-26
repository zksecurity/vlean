#!/usr/bin/env python3
"""Audit import providers from the circuit replay and a lean4export core index."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path


def certificate_key(path):
    return "/".join(Path(path).parts[-2:])


def audit(manifest, replay, index, unresolved):
    manifest_bytes = manifest.read_bytes()
    entries = {entry["name"]: entry for entry in json.loads(manifest_bytes)}
    files = {entry["file"]: name for name, entry in entries.items() if entry["file"]}
    names_by_core = defaultdict(list)
    core_by_name = {}
    with index.open() as stream:
        for line in stream:
            name, kind, core = line.rstrip("\n").split("\t")
            core_by_name[name] = core
            names_by_core[core].append((name, kind))

    checked = set()
    exports = set()
    uses = Counter()
    active = Counter()
    padded_rows = 0
    with replay.open() as stream:
        for line in stream:
            file, airs, rows, core, imports = line.rstrip("\n").split("\t")
            key = certificate_key(file)
            name = files[key]
            if name in checked or core_by_name[name] != core:
                raise ValueError(f"duplicate result or incorrect export core for {name}")
            checked.add(name)
            exports.add(core)
            active[int(airs)] += 1
            padded_rows = max(padded_rows, int(rows))
            wire_imports = imports.split(",") if imports else []
            if len(wire_imports) != entries[name]["imports"]:
                raise ValueError(f"import count differs from scan manifest for {name}")
            uses.update(wire_imports)
    if len(checked) != len(files):
        raise ValueError(f"{len(checked)} checked certificates, expected {len(files)}")

    reason_cores = Counter()
    reason_uses = Counter()
    unresolved_reasons = Counter()
    with unresolved.open("w") as stream:
        stream.write("core\tuses\tclassification\treason\tdeclarations\n")
        for core, count in sorted(uses.items(), key=lambda item: (-item[1], item[0])):
            if core in exports:
                continue
            known = names_by_core[core]
            classes = set()
            reasons = set()
            for name, _ in known:
                entry = entries.get(name)
                classes.add(entry["classification"] if entry else "unscanned")
                reasons.add((entry.get("reason") or "") if entry else "")
            classification = ",".join(sorted(classes)) or "unknown_core"
            reason = ",".join(sorted(reasons - {""}))
            unresolved_reasons[reason or "unspecified"] += 1
            names = ",".join(name for name, _ in known)
            reason_cores[classification] += 1
            reason_uses[classification] += count
            stream.write(f"{core}\t{count}\t{classification}\t{reason}\t{names}\n")

    report = {
        "manifest_sha256": sha256(manifest_bytes).hexdigest(),
        "circuit_debug_failures": len(files) - len(checked),
    }
    return {
        **report,
        "certificates": len(checked),
        "distinct_import_cores": len(uses),
        "import_occurrences": sum(uses.values()),
        "cores_with_checked_provider": len(exports.intersection(uses)),
        "occurrences_with_checked_provider": sum(uses[core] for core in exports),
        "unresolved_by_classification": {
            name: {"distinct_cores": count, "occurrences": reason_uses[name]}
            for name, count in sorted(reason_cores.items())
        },
        "maximum_active_airs": max(active),
        "certificates_above_100_active_airs": sum(
            count for airs, count in active.items() if airs > 100
        ),
        "maximum_total_padded_rows": padded_rows,
        "unresolved_distinct_cores_by_reason": dict(sorted(unresolved_reasons.items())),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("replay", type=Path)
    parser.add_argument("index", type=Path)
    parser.add_argument("unresolved", type=Path)
    args = parser.parse_args()
    result = audit(args.manifest, args.replay, args.index, args.unresolved)
    print(json.dumps(result, indent=2))
