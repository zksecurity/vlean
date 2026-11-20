"""Collate greedy.json, overlay.json and timemodel.json into docs/reports/greedy-init-estimate.json."""
import json, os
H = os.path.dirname(os.path.abspath(__file__))
g, o, t = (json.load(open(os.path.join(H, f))) for f in ("greedy.json", "overlay.json", "timemodel.json"))
FEAS = {
    "rows135k_mem10GiB": "feasible: largest K at most 50 M padded cells (high), inside the measured envelope (<= 94 M cells, 8.2 GiB)",
    "rows250k_mem10GiB": "feasible: largest K 35-93 M padded cells, at the edge of the measured envelope",
    "mem10GiB": "conditional: K memory fits 10 GiB only if a packed batch has <= ~170 padded cells per rule row; mid (200) predicts 10.5 GiB, high (370) 19 GiB",
    "mem16GiB": "dropped: 132-349 M cells per batch, at or beyond the 134 M-cell unit that failed at 14 GiB; no measured success above 94 M cells",
    "mem22GiB": "dropped: 173-457 M cells; needs an exclusive host (about 18 GiB is available next to the current residents) and is beyond any measurement",
}
def strip(d): return {k: v for k, v in d.items() if k != "per_batch"}
out = dict(
    date="2026-11-20", kind="estimate: simulation from saved scan records plus a time model from existing measurements; nothing was proved",
    inputs=dict(units="docs/reports/baseline-init-first35/analysis/units.json", coverage="docs/reports/baseline-init-first35/analysis/cov.txt",
                s1_overlay=o["_meta"]),
    budgets={k: dict(feasibility=FEAS[k], packing=strip(g[k]), size_as_premises=g[k + "_size_premises"],
                     time_h={sc: dict(sequential=t["saved"][k][sc]["sequential_h"], parallel=t["saved"][k][sc]["parallel_h"],
                                       stages_s=t["saved"][k][sc]["stages_s"], max_k_cells_m=t["saved"][k][sc]["max_k_cells_m"],
                                       max_k_mem_gib_linear_lower_bound=t["saved"][k][sc]["max_k_mem_gib_linear"],
                                       max_k_job_s=t["saved"][k][sc]["max_k_job_s"]) for sc in ("low", "mid", "high")},
                     s1_overlay=dict(batches=o[k]["batches"], covered=o[k]["covered"], excluded=o[k]["excluded"],
                                     size_as_premises_covered=o[k + "_size_premises"]["covered"],
                                     time_h={sc: t["s1_overlay"][k][sc]["sequential_h"] for sc in ("low", "mid", "high")}))
             for k in FEAS},
    time_model=dict(scenarios=t["scenarios"], calibration_against_10_6=t["calibration"]),
)
json.dump(out, open(os.path.join(H, "..", "greedy-init-estimate.json"), "w"), indent=1)
