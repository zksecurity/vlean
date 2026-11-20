#!/usr/bin/env python3
"""Rank strict-mode blockers on the syntactic unit graph (depgraph.py output).

usage: blockers.py DEPGRAPH.json OUT.json UNITS.ndjson...   (earlier files first)
Records combine as in the planner: an ok record wins over a resource limit; otherwise the
last file mentioning a unit wins. A blocker is a unit that is not ok, or is ok with more
rule rows than the 250,000-row batch budget. For each blocker: its members plus the
declarations whose only blocking ancestor it is ("sole"), and all transitive dependents
("total"). Greedy cumulative: repeatedly unblock the blocker that frees the most
declarations given those already chosen (sets truncated at K+1 blockers, exact for k <= K).
"""
import json, sys
BUDGET, K = 250_000, 30
g = {i: d for i, d in json.load(open(sys.argv[1]))["units"]}
out = sys.argv[2]
rec = {}
for p in sys.argv[3:]:
    for l in open(p):
        r = json.loads(l); i = r["index"]
        if i in rec and rec[i]["class"] == "ok" and r["class"] != "ok": continue
        r["_source"] = p; rec[i] = r
size = {i: len(r["members"]) for i, r in rec.items()}
def blocking(r):
    return r["class"] != "ok" or (r["rule_rows"] or 0) > BUDGET
blockers = {i for i, r in rec.items() if blocking(r)}
anc = {}   # unit -> frozenset of blocker ancestors (incl. itself), truncated
TOO_MANY = None
for i in sorted(g):
    s = set()
    many = False
    if i in blockers: s.add(i)
    for d in g[i]:
        a = anc[d]
        if a is TOO_MANY: many = True; break
        s |= a
        if len(s) > K + 1: many = True; break
    anc[i] = TOO_MANY if many else frozenset(s)
# total transitive dependents per blocker (exact, by forward propagation of reachability counts)
rev = {i: [] for i in g}
for i, ds in g.items():
    for d in ds: rev[d].append(i)
def total_dependents(b):
    seen = {b}; stack = [b]
    while stack:
        for j in rev[stack.pop()]:
            if j not in seen: seen.add(j); stack.append(j)
    return sum(size[j] for j in seen) - size[b]
sole = {b: 0 for b in blockers}
for i, a in anc.items():
    if a is not TOO_MANY and len(a) == 1:
        (b,) = a; sole[b] += size[i]
covered0 = sum(size[i] for i, a in anc.items() if a is not TOO_MANY and not a)
def describe(b):
    r = rec[b]
    return {"index": b, "name": r["name"], "members": size[b], "class": r["class"], "sub_class": r["sub_class"],
            "rule_rows": r["rule_rows"], "cap": r["reason"], "wall_seconds": r["wall_seconds"],
            "record": r["_source"], "sole_declarations": sole[b], "transitive_dependents": None}
ranked = sorted(blockers, key=lambda b: (-sole[b], b))
top = [describe(b) for b in ranked[:K]]
for t in top: t["transitive_dependents"] = total_dependents(t["index"])
chosen = set(); cum = []; covered = covered0
pending = [(i, a) for i, a in anc.items() if a is not TOO_MANY and a]
for k in range(K):
    gain = {}
    for i, a in pending:
        rest = a - chosen
        if len(rest) == 1:
            (b,) = rest; gain[b] = gain.get(b, 0) + size[i]
    if not gain: break
    b = max(gain, key=lambda x: (gain[x], -x))
    chosen.add(b); covered += gain[b]
    cum.append({"k": k + 1, "index": b, "name": rec[b]["name"], "gain": gain[b], "covered": covered})
summary = {"blocker_units": len(blockers), "blocker_declarations": sum(size[b] for b in blockers),
           "blocker_classes": {}, "covered_declarations": covered0,
           "excluded_by_dependency": sum(size.values()) - covered0 - sum(size[b] for b in blockers),
           "top_by_sole": top, "greedy_cumulative": cum}
for b in blockers:
    key = "over budget" if rec[b]["class"] == "ok" else f'{rec[b]["class"]}/{rec[b]["sub_class"]}'
    summary["blocker_classes"][key] = summary["blocker_classes"].get(key, 0) + size[b]
json.dump(summary, open(out, "w"), indent=1, ensure_ascii=False)
print(json.dumps({k: v for k, v in summary.items() if k not in ("top_by_sole", "greedy_cumulative")}))
for t in top[:12]: print(t["sole_declarations"], t["transitive_dependents"], t["name"], t["sub_class"], t["rule_rows"], t["cap"])
for c in cum[:10]: print(c)
