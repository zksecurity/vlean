"""Attach to each saved unit (baseline analysis/units.json) the scan cap that produced its final record.
Merge rule as in reconstruct.py / select.rs: records are read in the 15-file order; a later
resource-limit record never replaces an earlier ok one. Output: units_extra.json (index -> info, resource-limit units only)."""
import json, collections, os
ROOT = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(ROOT, "../../.."))
COV = [l.strip() for l in open(os.path.join(REPO, "docs/reports/baseline-init-first35/analysis/cov.txt"))]
RAISED = ("init-raised", "raised200", "final-init")      # scans run at the raised caps (11.15, 11.17)
U = json.load(open(os.path.join(REPO, "docs/reports/baseline-init-first35/analysis/units.json")))
final, attempts = {}, collections.defaultdict(list)
for p in COV:
    raised = any(s in p for s in RAISED)
    for l in open(os.path.join(REPO, p)):
        r = json.loads(l); i = r.get("index")
        if i is None: continue
        attempts[i].append((raised, r["class"], r.get("sub_class"), r.get("reason")))
        prev = final.get(i)
        if r["class"] == "resource-limit" and prev and prev[1]["class"] == "ok": continue
        final[i] = (raised, r)
out = {}
for u in U:                      # only resource-limit units are needed by greedy.py
    if u["reason"] != "resource-limit": continue
    i = u["idx"]; f = final.get(i)
    info = dict(final_raised=f[0] if f else None, sub_class=(f[1].get("sub_class") if f else None),
                cap=(f[1].get("reason") if f else None),
                raised_attempted=any(a[0] for a in attempts.get(i, [])))
    out[i] = info
json.dump(out, open(os.path.join(ROOT, "units_extra.json"), "w"))
c = collections.Counter()
for u in U:
    if u["reason"] == "resource-limit":
        o = out[u["idx"]]; c[("raised" if o["raised_attempted"] else "default-only", o["sub_class"])] += u["n"]
print(dict(c))
