#!/usr/bin/env python3
"""Choose the census pass-1 units: every first-pass capped unit plus fixed-seed first-pass samples."""
import gzip, json, random
from pathlib import Path

ROOT = Path("/root/vlean")
UNITS = ROOT/"docs/reports/certificate-reuse/init-units.ndjson.gz"
OUT = ROOT/"target/census"
SEED = 2026112201

units = [json.loads(l) for l in gzip.open(UNITS, "rt")]
assert len(units) == 58547
capped = sorted(u["index"] for u in units if u["class"] != "ok")
ok = sorted((u for u in units if u["class"] == "ok"), key=lambda u: u["index"])
assert len(capped) == 4073 and len(ok) == 54474
rng = random.Random(SEED)
# 100 uniform first-pass units: re-record and compare rule rows with the saved first pass.
check = sorted(rng.sample([u["index"] for u in ok], 100))
# Rows-to-cells sample: the 100 largest first-pass units and 40 per rule-row decile.
by_rows = sorted(ok, key=lambda u: (u["rule_rows"], u["index"]))
largest = sorted(u["index"] for u in by_rows[-100:])
deciles = []
n = len(by_rows)
for d in range(10):
    stratum = [u["index"] for u in by_rows[d*n//10:(d+1)*n//10]]
    deciles += rng.sample(stratum, 40)
first_pass = sorted(set(check) | set(largest) | set(deciles))
OUT.mkdir(parents=True, exist_ok=True)
(OUT/"pass1.json").write_text(json.dumps(sorted(set(capped) | set(first_pass))))
(OUT/"selection.json").write_text(json.dumps(dict(seed=SEED, capped=capped, first_pass_check=check,
    first_pass_largest=largest, first_pass_deciles=sorted(deciles)), indent=1))
print(len(capped), len(first_pass), len(set(capped) | set(first_pass)))
