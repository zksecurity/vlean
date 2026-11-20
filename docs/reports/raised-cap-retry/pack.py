#!/usr/bin/env python3
"""Simplified greedy packing of the strict plan, used only to choose realistic batch
compositions for the cross-unit redundancy measurement (not a substitute for vlean-plan).
Rule (DESIGN 10.19 / greedy-init-estimate): plannable = ok, within budget, no excluded
dependency; a unit is ready when all its dependencies are in earlier batches or the current
one; fill the current batch with the first ready unit (dependents of the current batch first,
then export order) that fits the row budget; close when none fits.
usage: pack.py DEPGRAPH.json OUT.json UNITS.ndjson...
"""
import json, sys, heapq
BUDGET = 250_000
g = {i: d for i, d in json.load(open(sys.argv[1]))["units"]}
rec = {}
for p in sys.argv[3:]:
    for l in open(p):
        r = json.loads(l); i = r["index"]
        if i in rec and rec[i]["class"] == "ok" and r["class"] != "ok": continue
        rec[i] = r
ok = set()
for i in sorted(g):
    r = rec[i]
    if r["class"] == "ok" and r["rule_rows"] <= BUDGET and all(d in ok for d in g[i]): ok.add(i)
rows = {i: rec[i]["rule_rows"] for i in ok}
rev = {i: [] for i in ok}
missing = {i: len(set(g[i])) for i in ok}
for i in ok:
    for d in set(g[i]): rev[d].append(i)
ready = [i for i in ok if missing[i] == 0]; heapq.heapify(ready)
batches = []
while ready:
    batch, used, near, skipped = [], 0, [], []
    while True:
        pick = None
        # dependents of the current batch first
        near.sort()
        for j, c in enumerate(near):
            if used + rows[c] <= BUDGET: pick = near.pop(j); break
        if pick is None:
            while ready:
                c = heapq.heappop(ready)
                if used + rows[c] <= BUDGET: pick = c; break
                skipped.append(c)
        if pick is None: break
        if pick in near: near.remove(pick)
        batch.append(pick); used += rows[pick]
        for t in rev[pick]:
            missing[t] -= 1
            if missing[t] == 0: near.append(t)
    for c in skipped + near: heapq.heappush(ready, c)
    batches.append({"units": batch, "rows": used})
json.dump({"batches": batches}, open(sys.argv[2], "w"))
print(len(batches), "batches", sum(len(b["units"]) for b in batches), "units")
