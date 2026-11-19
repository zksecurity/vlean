#!/usr/bin/env python3
"""Rebuild docs/reports/coverage-init.json from the recorded runs under target/.

After the full scan and coverage-shard-a, --selections writes the three JSON
index files used by the AIR, raised-cap and historical v9 follow-up commands.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

from coverage import ROOT, evidence_groups, uncovered_evidence

TARGET = ROOT / "target"
FULL = "coverage-final"
PIN = "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba"
METRICS = ("command", "commit", "wall_seconds", "sampled_peak_rss_bytes", "caps", "units",
           "declarations", "classes", "unit_classes")


def rows(run):
    with (TARGET / run / "units.ndjson").open() as source:
        for line in source:
            yield json.loads(line)


def summary(run):
    return json.loads((TARGET / run / "summary.json").read_text())


def metrics(run):
    data = summary(run)
    return {key: data[key] for key in METRICS}


def sha256(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def stratified_sample(groups):
    sample = []
    for group in groups.values():
        k = min(8, len(group))
        for i in range(k):
            sample.append(group[(2*i+1) * len(group) // (2*k)])
    return sorted(sample)


def shard_comparison(prefix):
    runs = [f"{prefix}-{part}" for part in ("a", "b")]
    first, second = [list(rows(run)) for run in runs]
    assert [r["index"] for r in first] == list(range(0, 58547, 100))
    for a, b in zip(first, second, strict=True):
        assert {k: v for k, v in a.items() if k != "wall_seconds"} == {
            k: v for k, v in b.items() if k != "wall_seconds"
        }
    return first, dict(first=metrics(runs[0]), second=metrics(runs[1]), all_non_timing_fields_match=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selections", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT / "docs/reports/coverage-init.json")
    args = parser.parse_args()
    base = summary(FULL)
    assert base["input_sha256"] == PIN
    member = {}
    blocks = Counter()
    evidence = Counter()
    steps = defaultdict(Counter)
    reasons = defaultdict(lambda: defaultdict(list))
    cohorts = defaultdict(list)
    named_stores = {}
    leaders = {row["name"] for row in base["largest_units"]}
    for r in rows(FULL):
        result = r["class"]
        for name in r["members"]:
            assert name not in member
            member[name] = (r["index"], result, r["sub_class"])
        if r["kind"] == "inductive-block":
            blocks[result] += 1
        if result == "resource-limit":
            cohorts[r["sub_class"]].append(r["index"])
        if result == "uncovered":
            evidence[uncovered_evidence(r)] += len(r["members"])
        if result in ("recorder-defect", "replay-reject", "kernel-reject", "not-attempted"):
            reasons[result][r["reason"]].extend(r["members"])
        for step in r["steps"]:
            steps[step][result] += len(r["members"])
        if r["name"] in leaders:
            largest = max(r["store_rows"].values())
            named_stores[r["name"]] = [k for k, v in r["store_rows"].items() if v == largest]
    assert len(member) == 59979 and sum(blocks.values()) == 605
    assert Counter(v[1] for v in member.values()) == Counter(base["classes"])
    old = json.loads((TARGET / "init-certificates-v9/manifest.json").read_text())
    v9 = [member[r["name"]] for r in old if r["file"]]
    assert len(v9) == 22758
    missing = sorted(index for index, result, _ in v9 if result != "ok")
    air = [r["index"] for r in rows("coverage-shard-a") if r["class"] == "ok"]
    sample = stratified_sample(cohorts)
    if args.selections:
        for filename, indices in [("coverage-cap-sample", sample), ("coverage-air-selection", air),
                                  ("coverage-v9-indices", missing)]:
            (TARGET / f"{filename}.json").write_text(json.dumps(indices) + "\n")
        return

    for leader in base["largest_units"]:
        leader["largest_store_names"] = named_stores[leader["name"]]
    base["inductive_blocks_by_class"] = blocks
    base["ordinary_units"] = base["units"] - sum(blocks.values())
    base["block_members"] = len(member) - base["ordinary_units"]
    base["diagnostics"] = {
        cls: [dict(reason=reason, count=len(names), examples=names[:20])
              for reason, names in sorted(details.items(), key=lambda item: -len(item[1]))]
        for cls, details in reasons.items()
    }
    base["uncovered_evidence_groups"] = evidence_groups(evidence)
    base["native_step_observations_by_outcome"] = dict(sorted(steps.items()))
    base["size_method"] = ("Nearest rank over ok certificates. Each block counts once. "
                           "Largest store is the maximum of the six recorded store row counts.")
    base["rss_method"] = ("Maximum of summed driver, loader and live worker RSS sampled every 100 ms; "
                          "shared resident pages counted once per process.")
    base["v9_emitted_declarations_by_current_class"] = Counter(result for _, result, _ in v9)
    assert [r["index"] for r in rows("coverage-v9-rest")] == missing
    base["v9_followup"] = metrics("coverage-v9-rest") | dict(
        selection="All formerly emitting v9 names that did not replay in the full scan.", indices=missing)
    first, comparison = shard_comparison("coverage-shard")
    fields = ["index", "name", "members", "class", "sub_class", "rule_rows", "store_rows"]
    values = [{k: r[k] for k in fields} for r in first]
    digest = hashlib.sha256(json.dumps(values, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    base["shard_reproducibility"] = comparison | dict(different_records=0, compared_fields=fields,
                                                      normalized_sha256=digest)
    air_rows = list(rows("coverage-air"))
    assert [r["index"] for r in air_rows] == air
    base["air_shard"] = metrics("coverage-air") | dict(
        selection="Unit index modulo 100 is zero and the first reference shard classified it ok. "
                  "The indices file is the JSON array of those indices in export order.")
    results = [dict(index=r["index"], name=r["name"], original_cap=member[r["name"]][2],
                    result=r["class"], sub_class=r["sub_class"], reason=r["reason"], rule_rows=r["rule_rows"])
               for r in rows("coverage-raised")]
    assert [r["index"] for r in results] == sample
    base["raised_caps"] = metrics("coverage-raised") | dict(
        selection="For each cap, sort units by export index. With k = min(8, n), take the zero-based "
                  "positions floor((2*i+1)*n/(2*k)) for i in 0..k-1.", sample=results)
    default, comparison = shard_comparison("coverage-default-shard")
    assert all(member[r["name"]][1:] == (r["class"], r["sub_class"]) for r in default)
    base["default_shard_reproducibility"] = comparison | dict(classes_match_full_scan=True, compared_units=len(default))
    reviewed, comparison = shard_comparison("coverage-reviewed")
    assert all(member[r["name"]][1:] == (r["class"], r["sub_class"]) for r in reviewed)
    base["reviewed_default_shard_reproducibility"] = comparison | dict(
        classes_match_full_scan=True, compared_units=len(reviewed))
    base["sub_class_method"] = ("Direct quotient admission/import and theorem retry take precedence. "
                                "Other uncovered primary labels are the lexicographically first native "
                                "observation. See uncovered_evidence_groups for complete sets and reasons.")
    units = TARGET / FULL / "units.ndjson"
    base["unit_results"] = dict(path=str(units.relative_to(ROOT)), sha256=sha256(units))
    args.output.write_text(json.dumps(base, indent=2) + "\n")


if __name__ == "__main__":
    main()
