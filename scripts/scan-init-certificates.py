#!/usr/bin/env python3
"""Reproduce the recorded four-shard Init scan, merge, and transport/schema audit."""
import argparse
import hashlib
from collections import Counter
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
INPUT_SHA = "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba"
COUNT = 59979


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prims", required=True)
    parser.add_argument("--baseline-manifest", type=Path)
    parser.add_argument("--merge-only", action="store_true", help="reuse four completed shard directories")
    parser.add_argument("--summary", type=Path, required=True)
    args = parser.parse_args()
    source = args.input.resolve()
    output = args.output.resolve()
    with source.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != INPUT_SHA:
            parser.error("input differs from the recorded Init export")
    if not args.merge_only:
        output.mkdir()
        children = []
        try:
            for part in range(4):
                with (output / f"part{part}.log").open("w") as log:
                    child = subprocess.Popen([
                        str(ROOT / "target/release/vlean-certify"), str(source),
                        str(output / f"part{part}"), "--all-supported", "--bincode",
                        "--scan-shard", f"{part}/4", "--max-rows", "10000",
                        "--prims", args.prims,
                    ], stdout=log, stderr=subprocess.STDOUT, cwd=ROOT)
                children.append(child)
            for child in children:
                if child.wait() != 0:
                    raise RuntimeError("scan failed; consult shard logs; manifest is incomplete")
        finally:
            for child in children:
                if child.poll() is None:
                    child.terminate()
            for child in children:
                child.wait()
    entries = []
    for part in range(4):
        rows = json.loads((output / f"part{part}/manifest.json").read_text())
        for row in rows:
            if row["index"] % 4 != part:
                raise ValueError("entry assigned to wrong shard")
            if row["file"] is not None:
                name = row["file"]
                if not name or Path(name).name != name:
                    raise ValueError("expected a local certificate filename")
                row["file"] = f"part{part}/{name}"
            entries.append(row)
    entries.sort(key=lambda row: row["index"])
    if [row["index"] for row in entries] != list(range(COUNT)):
        raise ValueError("missing, duplicate or out-of-range declaration indices")
    manifest = output / "manifest.json"
    manifest.write_text(json.dumps(entries, indent=2) + "\n")
    inspected = subprocess.run([
        str(ROOT / "target/release/examples/certificate-inspect"), str(output)
    ], check=True, capture_output=True, text=True, cwd=ROOT)
    # Only replace the summary after the complete audit succeeds.
    summary = json.loads(inspected.stdout)
    (output / "audit.json").write_text(inspected.stdout)
    # Per-attempt diagnostic strings stay in the manifest/audit. Coverage is
    # summarized by structured predicates and classes.
    summary.pop("errors", None)
    candidates = [r for r in entries if (r.get("target_evidence") or {}).get("candidate")]
    targets = [r for r in entries if (r.get("target_evidence") or {}).get("target")]
    classes = ("certificate_emitted", "extension_requirement", "resource_limit", "recorder_defect")
    def counts(rows):
        c = Counter(r["classification"] for r in rows)
        return {k: c[k] for k in classes}
    summary.update({"input_sha256": INPUT_SHA, "candidates": len(candidates), "target_set": len(targets),
                    "classifications": counts(entries),
                    "target_classifications": counts(targets),
                    "candidate_exclusion_clauses": dict(Counter(r["target_evidence"]["failed_clause"] for r in candidates if not r["target_evidence"]["target"])),
                    "target_defects": [{"name": r["name"], "reason": r["reason"]} for r in targets if r["classification"] == "recorder_defect"],
                    "row_budget": 10000,
                    "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest()})
    if args.baseline_manifest:
        previous = {r["name"]: r for r in json.loads(args.baseline_manifest.read_text())}
        cohort_names = {
            "recorded type disagrees with the official kernel port": "result_comparison",
            "level inequality is false": "equality_search",
            "unsupported certificate step: inst outside base calculus or out-of-range bvar": "substitution",
            "recording row limit exceeded: 10000": "row_budget",
            "excluded literal/projection node in certificate store": "hidden_nodes",
            "unsupported certificate step: iota or quotient reduction": "iota_or_quotient",
            "quotient import not supported by certificate v1": "quotient_import",
            "unsupported certificate step: LInst outside base calculus": "level_substitution",
        }
        cohorts = {}
        for row in candidates:
            old = previous[row["name"]]
            key = "emitted" if old["file"] else cohort_names.get(old["error"], "other")
            cohorts.setdefault(key, []).append(row)
        summary["baseline_candidate_cohorts"] = {
            k: {"candidates": len(rows), "target_set": sum(r["target_evidence"]["target"] for r in rows),
                "outcomes": counts(rows), "target_outcomes": counts([r for r in rows if r["target_evidence"]["target"]])}
            for k, rows in sorted(cohorts.items())}
    args.summary.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"manifest SHA-256: {hashlib.sha256(manifest.read_bytes()).hexdigest()}")
    print(f"schema/transport summary: {args.summary}")


if __name__ == "__main__":
    main()
