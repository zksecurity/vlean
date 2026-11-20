#!/usr/bin/env python3
"""Select units that are resource-limited in the combined S1 records (a later ok wins)."""
import json, sys
paths = sys.argv[1:-1]; out = sys.argv[-1]
state = {}
for p in paths:
    for line in open(p):
        r = json.loads(line)
        i = r["index"]
        if r["class"] == "ok" or i not in state:
            state[i] = r
capped = sorted(i for i, r in state.items() if r["class"] == "resource-limit")
json.dump(capped, open(out, "w"))
print(len(capped), "units", sum(len(state[i]["members"]) for i in capped), "declarations")
