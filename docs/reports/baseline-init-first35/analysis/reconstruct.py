"""Approximate the strict Init grouping of vlean-plan (select.rs at 0d9fcba) from the export and the
saved coverage records, without certificate replay. Writes per-batch rows/declaration counts."""
import json, sys, collections
EXPORT = "target/c3-native-init.ndjson"
COV = [l.strip() for l in open(sys.argv[1])]
ROWS = int(sys.argv[2]); MEM = 10240
names = {0: None}; expr_const = {}; expr_kids = {}; units = []
KID = ("fn", "arg", "type", "body", "value", "struct", "expr")
def nm(i):
    out = []
    while i:
        p, c = names[i]; out.append(c); i = p
    return ".".join(reversed(out))
for line in open(EXPORT):
    d = json.loads(line)
    if "ie" in d:
        i = d["ie"]
        for k, v in d.items():
            if k == "ie": continue
            if k == "const": expr_const[i] = v["name"]
            elif isinstance(v, dict):
                ks = tuple(v[x] for x in KID if x in v and isinstance(v[x], int))
                if ks: expr_kids[i] = ks
        continue
    if "in" in d:
        s = d.get("str") or d.get("num")
        names[d["in"]] = (s["pre"], s["str"] if "str" in d else str(s["i"])); continue
    if "il" in d or "meta" in d: continue
    if "inductive" in d:
        b = d["inductive"]; mem = [x["name"] for x in b["types"]] + [x["name"] for x in b["ctors"]] + [x["name"] for x in b["recs"]]
        roots = [x["type"] for x in b["types"] + b["ctors"] + b["recs"]] + [r["rhs"] for x in b["recs"] for r in x["rules"]]
        units.append((mem, roots, False))
    else:
        (k, v), = d.items()
        units.append(([v["name"]], [v[x] for x in ("type", "value") if x in v], True))
print("units", len(units), file=sys.stderr)
def deps(roots):
    seen = set(); st = list(roots); out = set()
    while st:
        e = st.pop()
        if e in seen: continue
        seen.add(e)
        c = expr_const.get(e)
        if c is not None: out.add(c)
        st.extend(expr_kids.get(e, ()))
    return out
cov = collections.defaultdict(dict)
for p in COV:
    for l in open(p):
        r = json.loads(l)
        rs = cov[r["name"]]
        if r["class"] == "resource-limit" and rs.get(r.get("index"), {}).get("class") == "ok": continue
        rs[r.get("index")] = r
def mib(r):
    return 1700 + min(-(-r * 41 // 10000), 1800) + -(-r * 111 // 10000) + -(-max(0, r - 700826) * 10 // 1000)
def fits(r, rows=ROWS, mem=MEM): return r <= rows and mib(r) <= mem
namecount = collections.Counter(nm(m[0]) for m, _, _ in units)
U = []
for idx, (mem, roots, simple) in enumerate(units):
    ent = [nm(m) for m in mem]
    rs = cov.get(ent[0], {})
    rec = rs.get(idx) or (rs.get(None) if namecount[ent[0]] == 1 else None)
    rows = (rec or {}).get("rule_rows") or 0
    if rec is None: reason = "uncovered"
    elif rec["members"] != ent: reason = "measurement members differ"
    elif rec["class"] != "ok": reason = rec["class"]
    elif rows == 0: reason = "missing row count"
    else: reason = None
    U.append(dict(idx=idx, mem=set(mem), ent=ent, simple=simple, rows=rows, reason=reason, wall=(rec or {}).get("wall_seconds") or 0.0,
                  deps=deps(roots) - set(mem)))
json.dump([dict(idx=u["idx"], n=len(u["ent"]), simple=u["simple"], rows=u["rows"], wall=u["wall"], reason=u["reason"],
                deps=sorted(u["deps"]), mem=sorted(u["mem"])) for u in U], open("target/baseline/analysis/units.json", "w"))
print("done", file=sys.stderr)
