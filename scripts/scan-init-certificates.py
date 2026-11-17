#!/usr/bin/env python3
"""Reproduce the recorded four-shard Init scan, merge, and transport/schema/ranked-premise audit."""
import argparse
import hashlib
from collections import Counter
import json
from pathlib import Path
import subprocess
import os
import shutil
import time
import math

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
    parser.add_argument("--max-rows", type=int, default=10000)
    parser.add_argument("--rerun-capped-from", type=Path,
                        help="reuse non-capped entries and rerun all row-capped indices")
    args = parser.parse_args()
    source = args.input.resolve()
    output = args.output.resolve()
    with source.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != INPUT_SHA:
            parser.error("input differs from the recorded Init export")
    previous_entries = None
    selected = None
    if args.rerun_capped_from:
        previous_entries = json.loads((args.rerun_capped_from / "manifest.json").read_text())
        # Legacy v7 classified non-target caps as extensions; select its original
        # cap diagnostic to include those attempts as well as target resource limits.
        selected = {r["index"] for r in previous_entries
                    if "row limit exceeded" in (r.get("error") or "")}
    if not args.merge_only:
        output.mkdir()
        if shutil.disk_usage(output).free < 5 * 1024**3:
            raise RuntimeError("less than 5 GiB free before scan")
        if selected is not None:
            (output / "scan-indices.json").write_text(json.dumps(sorted(selected)) + "\n")
        children = []
        try:
            for part in range(4):
                with (output / f"part{part}.log").open("w") as log:
                    command = [
                        str(ROOT / "target/release/vlean-certify"), str(source),
                        str(output / f"part{part}"), "--all-supported", "--bincode",
                        "--scan-shard", f"{part}/4", "--max-rows", str(args.max_rows),
                        "--prims", args.prims,
                    ]
                    if selected is not None:
                        command.extend(["--scan-indices", str(output / "scan-indices.json")])
                    child = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, cwd=ROOT)
                children.append(child)
            while any(child.poll() is None for child in children):
                if shutil.disk_usage(output).free < 6 * 1024**3:
                    raise RuntimeError("scan stopped to preserve 5 GiB free disk reserve")
                time.sleep(1)
            for child in children:
                if child.returncode != 0:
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
    if previous_entries is not None:
        if {r["index"] for r in entries} != selected:
            raise ValueError("rerun did not cover exactly the capped entries")
        for row in previous_entries:
            if row["index"] in selected:
                continue
            if row["file"] is not None:
                source_file = args.rerun_capped_from / row["file"]
                row["file"] = "retained/" + row["file"]
                destination = output / row["file"]
                destination.parent.mkdir(parents=True, exist_ok=True)
                if not destination.exists():
                    os.link(source_file, destination)
                elif not os.path.samefile(source_file, destination):
                    raise ValueError("retained certificate differs")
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
    classes = ("certificate_emitted", "outside_target_by_predicate", "resource_limit", "recorder_defect")
    def counts(rows):
        # Preserve historical manifests; their extension label only records exclusion.
        c = Counter("outside_target_by_predicate" if r["classification"] == "extension_requirement"
                    else r["classification"] for r in rows)
        return {k: c[k] for k in classes}
    def diagnostic_category(error):
        # Group diagnostic text only; do not infer a semantic failure cause.
        if error.startswith("unsupported certificate step: inst cannot carry "):
            return "unsupported certificate step: inst cannot carry <node>"
        return error
    non_target_failures = [r for r in entries if r["file"] is None
                           and not (r.get("target_evidence") or {}).get("target")]
    summary["non_target_failure_diagnostic_text"] = {
        "meaning": "Grouped error strings from attempted reconstruction; not a classification of causes",
        "entries": len(non_target_failures),
        "categories": dict(sorted(Counter(diagnostic_category(r.get("error") or "unknown")
                                          for r in non_target_failures).items())),
    }
    summary["outside_target_by_predicate"] = {
        "non_emitting_entries": len(non_target_failures),
        "reasons": dict(sorted(Counter(r["reason"] for r in non_target_failures).items())),
        "note": "Reasons are failed predicate clauses, not reconstruction failure causes; historical manifest labels are preserved",
    }
    summary.update({"input_sha256": INPUT_SHA, "candidates": len(candidates), "target_set": len(targets),
                    "classifications": counts(entries),
                    "target_classifications": counts(targets),
                    "candidate_exclusion_clauses": dict(Counter(r["target_evidence"]["failed_clause"] for r in candidates if not r["target_evidence"]["target"])),
                    "target_defects": [{"name": r["name"], "reason": r["reason"]} for r in targets if r["classification"] == "recorder_defect"],
                    "row_budgets": dict(Counter(str(r["row_budget"]) for r in entries)),
                    "rerun_entries": len(selected) if selected is not None else None,
                    "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest()})
    rule_counts = sorted(r["rules"] for r in entries if r["file"] is not None)
    summary["emitted_rule_rows_distribution"] = {
        "method": "nearest rank (ceil(p * n)), over emitted certificates",
        "median": rule_counts[math.ceil(0.5 * len(rule_counts)) - 1],
        "p90": rule_counts[math.ceil(0.9 * len(rule_counts)) - 1],
        "p99": rule_counts[math.ceil(0.99 * len(rule_counts)) - 1],
        "maximum": rule_counts[-1],
    }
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
