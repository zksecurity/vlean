#!/usr/bin/env python3
"""Select follow-up units or combine a default emission scan with all its cap retries."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import random
import shlex

from coverage import CLASSES, distribution


def rows(run):
    with (run / "units.ndjson").open() as source:
        for line in source:
            yield json.loads(line)


def summary(run):
    return json.loads((run / "summary.json").read_text())


def run_mode(data):
    argv = shlex.split(data["command"])
    if "--native-only" in argv:
        return "native"
    return "air" if "--air" in argv else "emission"


def combine(base, raised, native=False):
    first, second = summary(base), summary(raised)
    mode = "native" if native else "emission"
    if run_mode(first) != mode or run_mode(second) != mode:
        raise ValueError(f"expected two {mode} runs")
    if first["input_sha256"] != second["input_sha256"]:
        raise ValueError("export digests differ")
    follow = iter(rows(raised))
    counts = Counter(dict.fromkeys(("native-ok", *CLASSES) if native else CLASSES, 0))
    unit_counts, blocks = counts.copy(), Counter()
    sizes, stores = Counter(), Counter()
    ok_worker_seconds = 0
    expected_retries = 0
    unfolded = []
    rejected = {}
    default_defects = defaultdict(list)
    base_failures, combined_failures = Counter(), Counter()
    previous_index = -1
    observations, refused, defects = defaultdict(Counter), defaultdict(Counter), defaultdict(list)
    for row in rows(base):
        if row["index"] <= previous_index:
            raise ValueError("base units out of order")
        previous_index = row["index"]
        if row["class"] not in ("ok", "native-ok"):
            base_failures[(row["class"], row["sub_class"])] += len(row["members"])
        if row["class"] == "recorder-defect":
            default_defects[row["sub_class"]].extend(row["members"])
        if row["class"] != "resource-limit":
            ok_worker_seconds += row["wall_seconds"]
        if row["class"] == "resource-limit":
            expected_retries += 1
            replaced = next(follow)
            if any(row[k] != replaced[k] for k in ("index", "members", "name")):
                raise ValueError("raised scan must retry every capped unit in order")
            row = replaced
        key, n = row["class"], len(row["members"])
        counts[key] += n
        unit_counts[key] += 1
        if key not in ("ok", "native-ok"):
            combined_failures[(key, row["sub_class"])] += n
        if row["kind"] == "inductive-block":
            blocks[key] += 1
        if row["sub_class"] == "theorem-unfolding":
            unfolded.extend(row["members"])
        if key == "kernel-reject":
            rejected.update(dict.fromkeys(row["members"], row["reason"]))
        if key in ("uncovered", "recorder-defect"):
            refused[key][row["sub_class"]] += n
        if key == "recorder-defect":
            defects[row["sub_class"]].extend(row["members"])
        for step in row["steps"]:
            observations[key][step] += n
        if key == "ok":
            sizes[row["rule_rows"]] += 1
            stores[max(row["store_rows"].values())] += 1
    if (next(follow, None) or sum(counts.values()) != first["declarations"]
            or sum(unit_counts.values()) != first["units"] or expected_retries != second["units"]):
        raise ValueError("inconsistent unit partition")
    for run, data in [(base, first), (raised, second)]:
        with (run / "units.ndjson").open("rb") as f:
            data["unit_records_sha256"] = hashlib.file_digest(f, "sha256").hexdigest()
    first["recorder_defects"] = default_defects
    report = dict(default=first, retries=second, combined=dict(classes=counts, unit_classes=unit_counts,
                inductive_blocks=blocks, observed_steps=observations,
                refused_steps=refused, recorder_defects=defects, rule_rows=distribution(sizes),
                largest_store_rows=distribution(stores)))
    for data, failures in [(first, base_failures), (report["combined"], combined_failures)]:
        data["ranked_failures"] = [{"class": key, "sub_class": sub, "declarations": count}
                                   for (key, sub), count in failures.most_common()]
    report["provenance"] = dict(mode=mode, same_commit=first["commit"] == second["commit"],
                                both_clean=not (first["dirty"] or second["dirty"]))
    if native:
        report["combined"].update(theorem_unfold_names=unfolded, native_rejections=rejected)
    if first.get("shard_count", 1) > 1:
        factor = first["shard_count"]
        run = first["wall_seconds"] - first["load_seconds"]
        retry_run = second["wall_seconds"] - second["load_seconds"]
        base_seconds = first["load_seconds"] + factor * run
        retry_seconds = second["load_seconds"] + factor * retry_run
        report["extrapolation"] = dict(
            default_units_per_second=first["units"] / run,
            retry_units_per_second=second["units"] / retry_run,
            full_default_seconds=base_seconds, full_retry_only_seconds=retry_seconds,
            full_two_pass_seconds=base_seconds + retry_seconds,
            full_raised_only_seconds=retry_seconds + factor * ok_worker_seconds / second["workers"],
            method="Scale time after loading by the shard modulus. For a single raised-cap pass, "
                   "add default non-capped worker-seconds at raised concurrency. Assumes similar mix, "
                   "worker utilization and load; the systematic shard has no random-sample confidence interval.")
    return report


SAMPLE_SEED = 20261119
SAMPLE_SIZE = 400


def init_strata(base, prefix):
    capped = [r for r in rows(base) if r["class"] == "resource-limit"]
    measured = list(rows(prefix))
    if any(len(r["members"]) != 1 for r in capped):
        raise ValueError("Init count estimator requires one declaration per capped unit")
    for original, completed in zip(capped[:len(measured)], measured, strict=True):
        if (original["index"], original["members"]) != (completed["index"], completed["members"]):
            raise ValueError("raised prefix must match the capped list in export order")
    remaining = capped[len(measured):]
    chosen = sorted(random.Random(SAMPLE_SEED).sample([r["index"] for r in remaining], SAMPLE_SIZE))
    return measured, remaining, chosen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--raised", type=Path)
    mode.add_argument("--native-retry", type=Path, help="combine a native-only survey with its cap retries")
    mode.add_argument("--select", choices=("capped", "air200", "remaining400"))
    parser.add_argument("--prefix", type=Path, help="completed export-order raised-cap prefix")
    parser.add_argument("--air", type=Path, help="include the AIR run over the seeded 200 default successes")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.native_retry:
        result = combine(args.base, args.native_retry, native=True)
    elif args.raised:
        result = combine(args.base, args.raised)
        if args.air:
            ok = [r["index"] for r in rows(args.base) if r["class"] == "ok"]
            selected = sorted(random.Random(55).sample(ok, 200))
            debugged = list(rows(args.air))
            if (run_mode(summary(args.air)) != "air" or [r["index"] for r in debugged] != selected
                    or any(r["class"] != "ok" or r["phase"] != "air" for r in debugged)
                    or summary(args.air)["input_sha256"] != result["default"]["input_sha256"]):
                raise ValueError("AIR sample differs or did not pass")
            result["air"] = summary(args.air)
    elif args.select == "remaining400":
        if not args.prefix:
            parser.error("--select remaining400 requires --prefix")
        result = init_strata(args.base, args.prefix)[2]
    else:
        key = "ok" if args.select == "air200" else "resource-limit"
        result = [r["index"] for r in rows(args.base) if r["class"] == key]
        if args.select == "air200":
            result = sorted(random.Random(55).sample(result, 200))
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
