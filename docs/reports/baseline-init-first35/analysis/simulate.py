import json, sys, collections, statistics as st
U = json.load(open("target/baseline/analysis/units.json"))
def mib(r): return 1700 + min(-(-r*41//10000), 1800) + -(-r*111//10000) + -(-max(0, r-700826)*10//1000)
def plan(rows_budget, mem=10240, pack_inductives=False, first=None):
    fits = lambda r: r <= rows_budget and mib(r) <= mem
    avail = set(); groups = []; rows = 0; excl = collections.Counter(); count = 0
    for u in U:
        reason = u["reason"] or (None if fits(u["rows"]) else "over budget")
        if not reason and first is not None and count >= first: reason = "outside selection"
        if not reason and any(d not in avail for d in u["deps"]): reason = "dependency"
        if reason: excl[reason] += u["n"]; continue
        count += 1
        multi = u["simple"] or pack_inductives
        if not groups or not multi or not (pack_inductives or groups[-1][0]["simple"]) or not fits(rows + u["rows"]):
            groups.append([]); rows = 0
        groups[-1].append(u); rows += u["rows"]; avail.update(u["mem"])
    return groups, excl
def summary(groups, excl):
    r = [sum(u["rows"] for u in g) for g in groups]; n = [sum(u["n"] for u in g) for g in groups]
    q = lambda xs: [round(x) for x in st.quantiles(xs, n=10)] if len(xs) > 1 else xs
    return dict(batches=len(groups), covered=sum(n), excluded=dict(excl), rows_total=sum(r),
                rows_mean=round(sum(r)/len(r)), rows_median=st.median(r), rows_deciles=q(r), rows_max=max(r),
                decls_mean=round(sum(n)/len(n), 2), decls_median=st.median(n), decls_deciles=q(n), decls_max=max(n),
                inductive_batches=sum(1 for g in groups if not g[0]["simple"]),
                inductive_decls=sum(u["n"] for g in groups for u in g if not u["simple"]),
                single_unit_batches=sum(1 for g in groups if len(g) == 1),
                batches_under_1000_rows=sum(1 for x in r if x < 1000),
                batches_over_half_budget=sum(1 for x in r if x > 67500),
                rows_in_batches_over_half_budget=sum(x for x in r if x > 67500))
out = {}
for label, kw in [("first35_135000", dict(rows_budget=135000, first=35)),
                  ("strict_30000", dict(rows_budget=30000)),
                  ("strict_135000", dict(rows_budget=135000)),
                  ("strict_700826", dict(rows_budget=700826)),
                  ("strict_135000_pack_inductives", dict(rows_budget=135000, pack_inductives=True)),
                  ("strict_607000_pack_inductives", dict(rows_budget=607000, pack_inductives=True)),
                  ("strict_700826_pack_inductives", dict(rows_budget=700826, pack_inductives=True))]:
    out[label] = summary(*plan(**kw)); print(label, json.dumps(out[label]))
json.dump(out, open("target/baseline/analysis/simulation.json", "w"), indent=1)
