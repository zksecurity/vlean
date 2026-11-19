#!/usr/bin/env python3
"""Select follow-up units or combine a default emission scan with all its cap retries."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import random

from coverage import distribution


def rows(run):
    with (run / "units.ndjson").open() as source:
        for line in source:
            yield json.loads(line)


def summary(run):
    return json.loads((run / "summary.json").read_text())


def combine(base, raised):
    first, second = summary(base), summary(raised)
    if first["input_sha256"] != second["input_sha256"]:
        raise ValueError("export digests differ")
    follow = iter(rows(raised))
    counts, sizes, stores = Counter(), Counter(), Counter()
    observations, refused, defects = defaultdict(Counter), defaultdict(Counter), defaultdict(list)
    for row in rows(base):
        if row["class"] == "resource-limit":
            replaced = next(follow)
            if any(row[k] != replaced[k] for k in ("index", "members", "name")):
                raise ValueError("raised scan must retry every capped unit in order")
            row = replaced
        key, n = row["class"], len(row["members"])
        counts[key] += n
        if key in ("uncovered", "recorder-defect"):
            refused[key][row["sub_class"]] += n
        if key == "recorder-defect":
            defects[row["sub_class"]].extend(row["members"])
        for step in row["steps"]:
            observations[key][step] += n
        if key == "ok":
            sizes[row["rule_rows"]] += 1
            stores[max(row["store_rows"].values())] += 1
    if next(follow, None) or sum(counts.values()) != first["declarations"]:
        raise ValueError("inconsistent unit partition")
    for run, data in [(base, first), (raised, second)]:
        with (run / "units.ndjson").open("rb") as f:
            data["unit_records_sha256"] = hashlib.file_digest(f, "sha256").hexdigest()
    return dict(default=first, retries=second, combined=dict(classes=counts, observed_steps=observations,
                refused_steps=refused, recorder_defects=defects, rule_rows=distribution(sizes),
                largest_store_rows=distribution(stores)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--raised", type=Path)
    mode.add_argument("--select", choices=("capped", "air200"))
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.raised:
        result = combine(args.base, args.raised)
    else:
        key = "ok" if args.select == "air200" else "resource-limit"
        result = [r["index"] for r in rows(args.base) if r["class"] == key]
        if args.select == "air200":
            result = sorted(random.Random(55).sample(result, 200))
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
