#!/usr/bin/env python3
"""Aggregate certstat output into per-rule tables. usage: redundancy_tables.py OUT.json CENSUS.ndjson..."""
import json, sys, collections
units, groups = [], []
for p in sys.argv[2:]:
    for l in open(p):
        d = json.loads(l)
        (units if "unit" in d else groups).append(d.get("unit") or d.get("group"))
def agg_units(us):
    t = collections.defaultdict(lambda: {"ranked": None, "rows": 0, "distinct": 0, "rederived": 0})
    for u in us:
        for r, v in u["by_rule"].items():
            e = t[r]; e["ranked"] = v["ranked"]
            for k in ("rows", "distinct", "rederived"): e[k] += v[k]
    tot = {rk: {k: sum(e[k] for e in t.values() if e["ranked"] == rk) for k in ("rows", "rederived")} for rk in (True, False)}
    return {"units": len(us), "rule_rows": sum(u["rule_rows"] for u in us),
            "ranked": tot[True], "unranked": tot[False],
            "by_rule": dict(sorted(t.items(), key=lambda x: -x[1]["rows"]))}
big = [u for u in units if "certs2" in u["file"]]
typ = [u for u in units if "certs2" not in u["file"]]
out = {"ten_largest": agg_units(big), "typical": agg_units(typ),
       "per_unit": [{k: u[k] for k in ("file", "rule_rows", "ranked_rows", "distinct_ranked_conclusions", "repeated_ranked_rows",
                                       "unranked_rows", "distinct_unranked_conclusions", "premise_references",
                                       "premise_provider_matches_notation", "premise_provider_notation_not_comparable",
                                       "premise_references_outside_ranked_rows", "premise_references_ambiguous")}
                    | {"rederived_rows": sum(v["rederived"] for v in u["by_rule"].values())} for u in units],
       "groups": groups}
json.dump(out, open(sys.argv[1], "w"), indent=1)
for name in ("ten_largest", "typical"):
    a = out[name]; print("##", name, a["units"], a["rule_rows"], a["ranked"], a["unranked"])
    for r, v in list(a["by_rule"].items())[:15]:
        print(f'| `{r}` | {"ranked" if v["ranked"] else "structural"} | {v["rows"]:,} | {v["rederived"]:,} | {100*v["rederived"]/v["rows"]:.1f}% |')
for g in groups:
    print("## group", g["units"], g["ranked"], g["unranked"], g["conclusions_in_more_than_one_unit"])
    for r, v in sorted(g["by_rule"].items(), key=lambda x: -x[1]["rows"])[:12]:
        print(f'| `{r}` | {"ranked" if v["ranked"] else "structural"} | {v["rows"]:,} | {v["rederived_from_earlier_unit"]:,} | {v["rederived_within_own_unit"]:,} |')
