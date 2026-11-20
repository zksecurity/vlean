#!/usr/bin/env python3
"""Classify every previously capped unit from the retry passes and write the JSON summary parts.
usage: summarize.py CAPPED.json OUT.json PASS_UNITS.ndjson...   (later passes take precedence)"""
import json, sys, collections, statistics
BUDGET = 250_000
capped = json.load(open(sys.argv[1]))
final = {}
seen_in = collections.defaultdict(list)
for p in sys.argv[3:]:
    for l in open(p):
        r = json.loads(l); final[r["index"]] = r; seen_in[r["index"]].append(p)
out = {"capped_units": len(capped), "retried": sum(i in final for i in capped), "not_retried": [i for i in capped if i not in final]}
cls = collections.Counter(); findings = []; over = []; still = collections.Counter(); oks = []
for i in capped:
    r = final.get(i)
    if r is None: continue
    if r["class"] == "ok":
        oks.append(r["rule_rows"])
        if r["rule_rows"] <= BUDGET: cls["ok within budget"] += 1
        else:
            cls["ok over budget"] += 1; over.append({"index": i, "name": r["name"], "rule_rows": r["rule_rows"]})
    elif r["class"] == "resource-limit":
        cls["still capped"] += 1; still[f'{r["sub_class"]} at {r["reason"]}'] += 1
    else:
        cls[r["class"]] += 1
        findings.append({"index": i, "name": r["name"], "class": r["class"], "sub_class": r["sub_class"], "phase": r.get("phase"), "steps": r.get("steps")})
q = lambda xs, f: sorted(xs)[min(len(xs) - 1, int(f * len(xs)))] if xs else None
out.update({"classes": dict(cls), "still_capped_by_cap": dict(still), "over_budget": sorted(over, key=lambda x: -x["rule_rows"]),
            "findings": findings,
            "ok_rule_rows": {"count": len(oks), "median": q(oks, .5), "p90": q(oks, .9), "p99": q(oks, .99), "max": max(oks) if oks else None,
                             "histogram": {f"<= {b}": sum(1 for x in oks if x <= b) for b in (32768, 65536, 100000, 150000, 200000, 250000, 300000, 10**9)}},
            "per_pass": {p: dict(collections.Counter((json.loads(l)["class"], json.loads(l)["sub_class"]) .__str__() for l in open(p))) for p in sys.argv[3:]}})
json.dump(out, open(sys.argv[2], "w"), indent=1, ensure_ascii=False)
print(json.dumps({k: v for k, v in out.items() if k not in ("over_budget", "not_retried")}, indent=1)[:3000])
print("over budget", len(over), over[:10], "not retried", len(out["not_retried"]))
