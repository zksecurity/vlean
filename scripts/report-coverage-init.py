#!/usr/bin/env python3
"""Select follow-up units or combine a default emission scan with all its cap retries."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
import hashlib
import json
from math import comb
from pathlib import Path
import random
import shlex
import sqlite3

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


def population_interval(population, draws, successes, looks=1):
    """Invert exact hypergeometric tails, with a union bound over possible stops."""
    denom = comb(population, draws)

    def lower(observed):
        if not observed:
            return 0

        def in_interval(total):
            start = max(observed, draws - (population - total))
            tail = sum(comb(total, k) * comb(population - total, draws - k)
                       for k in range(start, min(total, draws) + 1))
            return (40 * looks) * tail >= denom

        return bisect_left(range(population + 1), True, key=in_interval)

    return [lower(successes), population - lower(draws - successes)]


def measured_summary(run, records):
    interrupted = (run / "interruption.json").is_file()
    data = json.loads((run / "interruption.json").read_text()) if interrupted else summary(run)
    classes, failures, defects = Counter(), Counter(), defaultdict(list)
    observations = defaultdict(Counter)
    totals = defaultdict(Counter)
    other_nat = {"div", "gcd", "land", "lor", "mod", "mul", "pow", "shiftLeft", "shiftRight", "sub", "xor"}
    for r in records:
        n = len(r["members"])
        key = r["class"]
        classes[key] += n
        if key != "ok":
            failures[key, r["sub_class"]] += n
        if key == "recorder-defect":
            defects[r["sub_class"]].extend(r["members"])
        if r["steps"]:
            totals[key]["any_observation"] += n
        if other_nat.intersection(r["steps"]):
            totals[key]["nat_beyond_succ_and_beq"] += n
        for step in r["steps"]:
            observations[key][step] += n
    if interrupted:
        unit_counts = Counter(r["class"] for r in records)
        ok = [r for r in records if r["class"] == "ok"]
        data.update(units=len(records), declarations=sum(classes.values()),
                    classes={k: classes[k] for k in CLASSES}, unit_classes=unit_counts,
                    sub_classes=Counter(r["sub_class"] for r in records), observed_steps=observations,
                    refused_steps={k: {sub: n for (cls, sub), n in failures.items() if cls == k}
                                   for k in ("uncovered", "recorder-defect")},
                    rule_rows=distribution(Counter(r["rule_rows"] for r in ok)),
                    largest_store_rows=distribution(Counter(max(r["store_rows"].values()) for r in ok)),
                    unexpected_exits=[r for r in records if r["class"] == "not-attempted"])
    if classes != Counter(data["classes"]) or len(records) != data["units"]:
        raise ValueError(f"rows disagree with summary in {run}")
    if any(counts != Counter(data["observed_steps"][key]) for key, counts in observations.items()):
        raise ValueError(f"observations disagree with summary in {run}")
    data["ranked_failures"] = [{"class": key, "sub_class": sub, "declarations": n}
                               for (key, sub), n in failures.most_common()]
    data["recorder_defects"] = defects
    data["native_observation_totals_by_class"] = totals
    with (run / "units.ndjson").open("rb") as f:
        data["unit_records_sha256"] = hashlib.file_digest(f, "sha256").hexdigest()
    return data


def estimate_init(base, prefix_dir, sample_dir):
    prefix, remaining, indices = init_strata(base, prefix_dir)
    sample = list(rows(sample_dir))
    original = {r["index"]: r["members"] for r in remaining}
    if ([r["index"] for r in sample] != indices[:len(sample)]
            or any(r["members"] != original[r["index"]] for r in sample)):
        raise ValueError("sample differs from seeded remainder selection")
    default_rows = list(rows(base))
    full = measured_summary(base, default_rows)
    early = measured_summary(prefix_dir, prefix)
    survey = measured_summary(sample_dir, sample)
    if (any(run_mode(d) != "emission" or d["input_sha256"] != full["input_sha256"]
            for d in [full, early, survey]) or early["caps"] != survey["caps"]):
        raise ValueError("incompatible scans")
    partial = len(sample) < SAMPLE_SIZE
    if not sample or (partial and not survey.get("interrupted")):
        raise ValueError("partial sample requires an interruption record")
    upper_index = sample[-1]["index"] if partial else default_rows[-1]["index"]
    within = [r for r in default_rows if r["index"] <= upper_index]
    population = sum(r["index"] <= upper_index for r in remaining)
    # Given the kth order statistic, earlier ranks are a uniform sample from
    # the population strictly below it. The terminal unit is known exactly.
    boundary = [sample[-1]] if partial else []
    random_rows = sample[:-1] if partial else sample
    random_counts = Counter(r["class"] for r in random_rows)
    draws, frame = len(random_rows), population - len(boundary)
    looks = SAMPLE_SIZE if partial else 1
    extras = []
    if partial:
        with sqlite3.connect(f"{(sample_dir / 'rows.sqlite').resolve().as_uri()}?mode=ro", uri=True) as db:
            for pos, raw in db.execute("SELECT position,row FROM results ORDER BY position"):
                r = json.loads(raw)
                if (r["index"] != indices[pos] or r["members"] != original[r["index"]]
                        or (pos < len(sample) and r != sample[pos])):
                    raise ValueError("spool does not agree with sample")
                if pos >= len(sample):
                    extras.append(r)
    rule_sizes, store_sizes = Counter(), Counter()
    for records, weight in ((within, draws), (prefix, draws), (boundary, draws), (random_rows, frame)):
        for row in records:
            if row["class"] == "ok":
                rule_sizes[row["rule_rows"]] += weight
                store_sizes[max(row["store_rows"].values())] += weight

    def size_estimate(sizes):
        quantiles = distribution(sizes)
        return dict(median_estimate=quantiles["median"], p99_estimate=quantiles["p99"],
                    maximum_observed=quantiles["maximum"])

    known = Counter()
    for r in within:
        if r["class"] != "resource-limit":
            known[r["class"]] += len(r["members"])
    groups = dict(replayed=["ok"], stayed_capped=["resource-limit"],
                  refused=["uncovered", "recorder-defect"],
                  other=[k for k in CLASSES if k not in
                         ("ok", "resource-limit", "uncovered", "recorder-defect")])

    def totals(keys):
        observed, prefix_count, default_count = [
            sum(counts.get(k, 0) for k in keys)
            for counts in (random_counts, early["classes"], known)]
        last = sum(r["class"] in keys for r in boundary)
        estimate = frame * observed / draws + last
        lower, upper = population_interval(frame, draws, observed, looks)
        lower += last
        upper += last

        def shifted(shift):
            return dict(estimate=round(estimate + shift, 3),
                        marginal_95_interval=[lower + shift, upper + shift])

        return dict(sample_count=observed + last, prefix_count=prefix_count,
                    sampled_range_capped_remainder=shifted(0),
                    all_initially_capped_in_range=shifted(prefix_count),
                    all_declarations_in_range=shifted(prefix_count + default_count))

    return dict(default=full, raised_prefix=early, raised_sample=survey,
                selection=dict(prefix_units=len(prefix), prefix_last_index=prefix[-1]["index"],
                               original_remainder=len(remaining), intended_sample_units=SAMPLE_SIZE,
                               ordered_sample_units=len(sample), seed=SAMPLE_SEED, partial=partial,
                               last_covered_index=upper_index, capped_remainder_in_range=population,
                               all_declarations_in_range=sum(len(r["members"]) for r in within),
                               capped_above_range=len(remaining)-population,
                               additional_completed_above_range=extras,
                               capped_above_range_without_outcome=len(remaining)-population-len(extras),
                               unit_weight="Every default-capped unit is one declaration.",
                               method="Uniform 400-unit draw without replacement from the capped list "
                                      "after the measured prefix. Processing was in sorted export order. "
                                      "Only the contiguous completed sample prefix enters the estimate. "
                                      "Isolated later spool records are retained as individual outcomes."),
                raised_estimate=dict(
                    scope="Only export indices through last_covered_index inclusive. No point estimate "
                          "or sampling interval for the upper range or whole Init.",
                    method="Condition on the final sampled index. Count that unit exactly and expand "
                           "the preceding sampled counts by the population-to-sample ratio strictly "
                           "below it in the remainder. Add the measured early stratum and known "
                           "non-capped outcomes within range. Invert hypergeometric tails with "
                           "Bonferroni adjustment for all 400 possible prefix lengths, preserving "
                           "at least 95% marginal coverage at a data-dependent stopping position. "
                           "Intervals exclude run-to-run changes in wall and memory outcomes.",
                    rule_rows=size_estimate(rule_sizes), largest_store_rows=size_estimate(store_sizes),
                    size_method="Weighted empirical quantiles among replayed certificates; in-range default, "
                                "measured prefix, and boundary successes have weight one. Earlier sampled "
                                "successes have inverse conditional inclusion probability. The maximum "
                                "is the largest observed certificate.",
                    outcomes={k: totals(v) for k, v in groups.items()},
                    classes={k: totals([k]) for k in CLASSES}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--raised", type=Path)
    mode.add_argument("--sample", type=Path, help="estimate Init coverage from the random remainder sample")
    mode.add_argument("--native-retry", type=Path, help="combine a native-only survey with its cap retries")
    mode.add_argument("--select", choices=("capped", "air200", "remaining400", "prefix"))
    parser.add_argument("--prefix-size", type=int, help="number of default-capped units in the early stratum")
    parser.add_argument("--prefix", type=Path, help="completed export-order raised-cap prefix")
    parser.add_argument("--air", type=Path, help="include the AIR run over the seeded 200 default successes")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.sample:
        if not args.prefix:
            parser.error("--sample requires --prefix")
        result = estimate_init(args.base, args.prefix, args.sample)
    elif args.native_retry:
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
        if args.select == "prefix":
            if args.prefix_size is None or not 0 < args.prefix_size <= len(result):
                parser.error("--select prefix requires a valid --prefix-size")
            result = result[:args.prefix_size]
        if args.select == "air200":
            result = sorted(random.Random(55).sample(result, 200))
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
