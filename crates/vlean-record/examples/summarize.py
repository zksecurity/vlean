"""Check the coverage of a library sweep and summarize typing overlap."""
import json
import sys
from collections import Counter

header = json.loads(next(sys.stdin))
samples = Counter()
completed = []
failed = []
rows = closed = 0
elapsed = None
for line in sys.stdin:
    batch = json.loads(line)
    if elapsed is not None:
        sys.exit("Unexpected data after the end of the sweep")
    if "record_s" in batch:
        elapsed = batch["record_s"]
        continue
    first = batch["first"]
    end = first + batch["units"]
    completed.append((first, end))
    if "error" in batch:
        if end != first + 1:
            sys.exit("Expected a single refused unit")
        failed.append(batch)
    else:
        samples.update(batch["typing"]["sample"])
        closed += batch["typing"]["closed"]
        rows += batch["rows"]

if elapsed is None:
    sys.exit("Incomplete sweep")
cursor = 0
for first, end in sorted(completed):
    if cursor != first or end <= first:
        sys.exit(f"Gap or overlap at unit {cursor}")
    cursor = end
if cursor != header["units"]:
    sys.exit(f"Expected {header['units']} units, covered {cursor}")

print(json.dumps(dict(
    header=header,
    recorded=cursor - len(failed),
    batches=len(completed) - len(failed),
    rules=rows,
    record_s=elapsed,
    closed_typing_rows=closed,
    sampled_distinct=len(samples),
    sampled_batch_occurrences=sum(samples.values()),
    sampled_shared=sum(n > 1 for n in samples.values()),
    refused=sorted(failed, key=lambda x: x["first"]),
), indent=2))
