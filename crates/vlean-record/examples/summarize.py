"""Check one outcome per admission unit and summarize global row sharing."""
import json
import sys
from collections import Counter

header = json.loads(next(sys.stdin))
samples = Counter()
completed = bytearray(header["units"])
failed = []
rows = sampled_rows = 0
elapsed = None
for line in sys.stdin:
    term = json.loads(line)
    if elapsed is not None:
        sys.exit("Unexpected data after the end of the sweep")
    if "record_s" in term:
        elapsed = term["record_s"]
        continue
    i = term["unit"]
    if i < 0 or i >= len(completed) or completed[i]:
        sys.exit(f"Invalid or duplicate unit {i}")
    completed[i] = 1
    if "error" in term:
        failed.append(term)
    else:
        samples.update(set(term["sample"]))
        sampled_rows += len(term["sample"])
        rows += term["rows"]

if elapsed is None or not all(completed):
    sys.exit(f"Incomplete sweep, covered {sum(completed)} of {len(completed)} units")

print(json.dumps(dict(
    header=header,
    recorded=len(completed) - len(failed),
    rules=rows,
    record_s=elapsed,
    sampled_rule_occurrences=sampled_rows,
    sampled_distinct=len(samples),
    sampled_shared_between_terms=sum(n > 1 for n in samples.values()),
    refused=sorted(failed, key=lambda x: x["unit"]),
), indent=2))
