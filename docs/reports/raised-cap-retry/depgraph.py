#!/usr/bin/env python3
"""Unit dependency graph of an Init lean4export, keyed by coverage unit index.

Edges are syntactic constant references: a declaration's type and value; for an inductive
block, its type, constructor and recursor types and recursor rule right-hand sides; projection
type names. This is a stand-in for the importer's edges (validated in the report against
the planner's strict exclusion count). Output: JSON {"units": [[index, [dep unit indices...]], ...]}.
usage: depgraph.py EXPORT UNITS.ndjson OUT.json
"""
import json, sys
export, units_path, out = sys.argv[1:]
names = {0: ""}
kids = {}     # expr id -> tuple of child expr ids
const = {}    # expr id -> name id (const and proj type names)
decls = {}    # name id -> list of root expr ids
with open(export) as f:
    for line in f:
        d = json.loads(line)
        if "in" in d:
            s = d.get("str") or d.get("num")
            names[d["in"]] = names[s["pre"]] + ("." if names[s["pre"]] else "") + str(s.get("str", s.get("i")))
        elif "ie" in d:
            i = d["ie"]
            if "app" in d: kids[i] = (d["app"]["fn"], d["app"]["arg"])
            elif "lam" in d: kids[i] = (d["lam"]["type"], d["lam"]["body"])
            elif "forallE" in d: kids[i] = (d["forallE"]["type"], d["forallE"]["body"])
            elif "letE" in d: kids[i] = (d["letE"]["type"], d["letE"]["value"], d["letE"]["body"])
            elif "proj" in d: kids[i] = (d["proj"]["struct"],); const[i] = d["proj"]["typeName"]
            elif "const" in d: const[i] = d["const"]["name"]
            elif "mdata" in d: kids[i] = (d["mdata"]["expr"],)
        elif "inductive" in d:
            b = d["inductive"]; roots = []
            for t in b["types"]: roots.append(t["type"])
            for c in b["ctors"]: roots.append(c["type"])
            for r in b["recs"]:
                roots.append(r["type"]); roots += [x["rhs"] for x in r["rules"]]
            for x in b["types"] + b["ctors"] + b["recs"]: decls[x["name"]] = roots
        elif "meta" not in d and "il" not in d:
            (k, v), = d.items()
            decls[v["name"]] = [v["type"]] + ([v["value"]] if "value" in v else [])
unit_of = {}; units = []
for line in open(units_path):
    r = json.loads(line); units.append(r)
    for m in r["members"]: unit_of[m] = r["index"]
byname = {names[n]: n for n in decls}
result = []
for r in units:
    seen = set(); deps = set(); stack = []
    for m in r["members"]: stack += decls[byname[m]]
    while stack:
        e = stack.pop()
        if e in seen: continue
        seen.add(e)
        if e in const:
            u = unit_of.get(names[const[e]])
            if u is not None and u != r["index"]: deps.add(u)
        stack.extend(kids.get(e, ()))
    result.append([r["index"], sorted(deps)])
json.dump({"units": result}, open(out, "w"))
print(len(result), "units", sum(len(d) for _, d in result), "edges")
