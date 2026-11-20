"""Sequential pipeline time model calibrated on run 1 (inference, not measurement)."""
import json, sys
sys.argv = [sys.argv[0]]
exec(open("target/baseline/analysis/simulate.py").read().split("out = {}")[0])
CERT0, K0, L0 = 15.62, 19.65, 17.71          # run 1 means per job (s), batches <= 720 rows
J0B, JB, LIFT, FINAL = 28.5, 16.6, 16.8, 5.6  # run 1 binary J0, binary J, mean of 2 lifts, final
K_BIG, L_BIG = 54.34, 30.0                    # B4 model values (10.6 means), proof-only
RAMP = 83645                                  # smallest 10.6 K measurement
def model(groups, scenario):
    t = dict(certificate=0.0, kernel=0.0, link=0.0, join=0.0, final=FINAL)
    for g in groups:
        r = sum(u["rows"] for u in g); f = min(1.0, r / RAMP)
        t["certificate"] += CERT0 + sum(u["wall"] for u in g)
        kbig = K_BIG + (K0 if scenario == "high" else 0.0)
        lbig = L_BIG + (L0 if scenario == "high" else 0.0) if scenario != "low" else L0
        t["kernel"] += K0 + (kbig - K0) * f
        t["link"] += L0 + (lbig - L0) * f
    b = len(groups); j0 = b // 2; jb = b - 1 - j0
    t["join"] = j0 * J0B + jb * JB + 2 * LIFT
    t["total_h"] = sum(t.values()) / 3600
    return {k: round(v, 1) if k != "total_h" else round(v, 2) for k, v in t.items()}
out = {}
for label, kw in [("first35_135000", dict(rows_budget=135000, first=35)),
                  ("strict_135000", dict(rows_budget=135000)),
                  ("strict_30000", dict(rows_budget=30000)),
                  ("strict_135000_pack_inductives", dict(rows_budget=135000, pack_inductives=True)),
                  ("strict_607000_pack_inductives", dict(rows_budget=607000, pack_inductives=True))]:
    g, _ = plan(**kw)
    out[label] = {s: model(g, s) for s in ("low", "mid", "high")}
    out[label]["batches"] = len(g)
    print(label, json.dumps(out[label]))
json.dump(out, open("target/baseline/analysis/timemodel.json", "w"), indent=1)
