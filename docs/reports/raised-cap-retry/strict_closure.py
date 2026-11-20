#!/usr/bin/env python3
"""Strict-mode exclusion closure on the syntactic unit graph (depgraph.py output).
usage: strict_closure.py DEPGRAPH.json UNITS.ndjson BLOCKED.json
Prints declarations blocked directly and by dependency."""
import json, sys
g = {i: d for i, d in json.load(open(sys.argv[1]))["units"]}
members = {}
for l in open(sys.argv[2]):
    r = json.loads(l); members[r["index"]] = len(r["members"])
blocked = set(json.load(open(sys.argv[3])))
excl = set()
for i in sorted(g):  # export order is a topological order
    if i in blocked or any(d in excl for d in g[i]): excl.add(i)
dep = excl - blocked
print("direct", sum(members[i] for i in blocked), "dependency", sum(members[i] for i in dep),
      "covered", sum(members.values()) - sum(members[i] for i in excl))
