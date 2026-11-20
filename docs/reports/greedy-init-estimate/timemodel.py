"""Wall-time model for the greedy plans (inference from existing measurements; nothing is proved here).

Each stage = fixed cost (run 1 per-job means, 16 Rayon threads, idle host) + a size term whose
coefficient comes from the larger single-unit measurements of DESIGN.md 10.4, 10.6 and 10.12
(8 Rayon threads, loaded host), converted to run-1 conditions where stated. See the report for
the derivation of every number. Scenarios: low / mid / high.
"""
import json, os, math, sys

HERE = os.path.dirname(os.path.abspath(__file__))

# Run 1 (docs/reports/baseline-init-first35/report.md, analysis/run1-stats.json): per-job means, s
CERT0, K0, L0 = 15.62, 19.65, 17.71
J0B, JB, LIFT_LJ0, LIFT_J0J, FINAL, PLAN0 = 28.5, 16.6, 19.2, 14.3, 5.6, 17.1

SC = {
    # cert_f: fraction of the scan's per-unit wall seconds spent again in emission+replay (certificate job and plan)
    # k_setup: s per rule row (replay + trace generation), 10.6 setup_s: 2.9 s @ 83,645 ... 13.6 s @ 700,826
    # k_prove: s per million padded K cells above the ~1 M cells of a tiny batch (10.4 vs 10.6, x0.556 for threads)
    # cpr: padded K cells per rule row of a packed batch (10.6: 134 ... 289 old recorder; 367 rebased unit 4650)
    # l_alpha: link time elasticity in link cells; j_alpha: J0 time elasticity in child link cells
    "low":  dict(cert_f=0.5,  k_setup=1.0e-5, k_prove=0.12, cpr=140, l_alpha=0.5,  j_alpha=0.0, kw=0.0),
    "mid":  dict(cert_f=0.75, k_setup=1.5e-5, k_prove=0.20, cpr=200, l_alpha=0.75, j_alpha=0.25, kw=0.75),
    "high": dict(cert_f=1.0,  k_setup=2.0e-5, k_prove=0.35, cpr=370, l_alpha=1.0,  j_alpha=0.5, kw=1.5),
}
P2_BASE = 27000          # link Poseidon2 rows from its own verifier work (B1: 29,240 enabled with 2,146 link requests)
P2_W = 301               # Poseidon2 AIR columns in the link (docs/reports/b1-link.json)
L_CELLS0 = 30.1e6        # B1 link padded cells at a 32,768-row Poseidon2 trace (10.12)
STACK = 2 ** 24          # K stacked height under app(24)


def pow2(x): return 1 << max(0, math.ceil(math.log2(max(1, x))))


def mem_gib(cells_m):
    """Least-squares line through the five completed K peaks of 10.6 (2.31..8.16 GiB at 24..94 M cells).
    The two failures (134 M and 196 M cells) exceeded 14 GiB, i.e. lie above this line: treat as a lower bound."""
    return 0.55 + 0.082 * cells_m


def batch_times(b, s):
    r = b["rows"]
    cells_m = max(1.0, s["cpr"] * r / 1e6)
    k_cols = math.ceil(cells_m * 1e6 / STACK)
    cert = CERT0 + s["cert_f"] * b["wall"]
    k = K0 + s["k_setup"] * r + s["k_prove"] * (cells_m - 1.0)
    p2 = pow2(P2_BASE + b["link_compressions"])
    l_cells = L_CELLS0 + P2_W * (p2 - 32768) + 45 * pow2(b["path_rows"])
    lf = l_cells / L_CELLS0
    link = L0 * lf ** s["l_alpha"] + s["kw"] * max(0, k_cols - 6)   # K-width term: unmeasured beyond 6 columns
    return dict(cert=cert, k=k, link=link, link_factor=lf, cells_m=cells_m, k_cols=k_cols, p2=p2,
                k_mem_gib=mem_gib(cells_m))


def plan_time(res, s):
    per = res["per_batch"]
    t = dict(planning=PLAN0 + s["cert_f"] * sum(b["wall"] for b in per), certificate=0.0, kernel=0.0, link=0.0)
    lfs = []; mx = dict(k=0, cells=0, mem=0, p2=0, kcols=0)
    for b in per:
        x = batch_times(b, s)
        t["certificate"] += x["cert"]; t["kernel"] += x["k"]; t["link"] += x["link"]; lfs.append(x["link_factor"])
        mx = dict(k=max(mx["k"], x["k"]), cells=max(mx["cells"], x["cells_m"]), mem=max(mx["mem"], x["k_mem_gib"]),
                  p2=max(mx["p2"], x["p2"]), kcols=max(mx["kcols"], x["k_cols"]))
    j = res["joins"]; lf = sum(lfs) / len(lfs)
    t["join"] = (j.get("binary J0", 0) * J0B * lf ** s["j_alpha"] + j.get("binary J", 0) * JB
                 + j.get("lift L->J0", 0) * LIFT_LJ0 * lf ** s["j_alpha"] + j.get("lift J0->J", 0) * LIFT_J0J)
    t["final"] = FINAL
    seq = sum(t.values())
    # Parallel (inferred): certificates (1.2 cores, 0.5 GiB) overlap with proofs; proofs ran at 76-80 % of 16 cores in
    # run 1, so filling the idle share gives at most ~1.25-1.3x on proof work; planning stays serial.
    proofs = t["kernel"] + t["link"] + t["join"]
    first_cert = t["certificate"] / len(per)
    par = {}
    for name, speed in (("certs_overlapped", 1.0), ("two_proof_jobs", 1.15), ("ideal_cpu_fill", 1.30)):
        par[name] = t["planning"] + first_cert + proofs / speed + FINAL
    return dict(stages_s={k: round(v) for k, v in t.items()}, sequential_h=round(seq / 3600, 2),
                parallel_h={k: round(v / 3600, 2) for k, v in par.items()},
                max_k_job_s=round(mx["k"], 1), max_k_cells_m=round(mx["cells"], 1), max_k_stacked_cols=mx["kcols"],
                max_k_mem_gib_linear=round(mx["mem"], 1), max_link_p2_rows=mx["p2"], mean_link_cell_factor=round(lf, 3))


def run(src):
    d = json.load(open(os.path.join(HERE, src)))
    out = {}
    for label, res in d.items():
        if label.startswith("_") or "per_batch" not in res: continue
        out[label] = dict(batches=res["batches"], covered=res["covered"],
                          **{sc: plan_time(res, SC[sc]) for sc in SC})
        print(src, label, res["batches"], res["covered"],
              {sc: (out[label][sc]["sequential_h"], out[label][sc]["parallel_h"]["two_proof_jobs"]) for sc in SC},
              file=sys.stderr)
    return out


def calibration():
    """Check the K model against run 1 (tiny batches) and the converted 10.6 single units."""
    rows = []
    for unit, r, cells, setup, prove in [(4385, 83645, 24.2, 2.94, 53.09), (4416, 146490, 31.0, 4.43, 62.20),
                                         (4419, 308925, 45.5, 5.46, 43.82), (4650, 437979, 92.3, 12.09, 56.01),
                                         (4014, 700826, 93.8, 13.63, 56.58)]:
        conv = 0.556 * (setup + prove)   # 8 -> 16 threads and load, from B3 PhaseA K (35.3 s/job) vs run 1 (19.65 s)
        model = {sc: round(K0 + SC[sc]["k_setup"] * r + SC[sc]["k_prove"] * (cells - 1), 1) for sc in SC}
        rows.append(dict(unit=unit, rows=r, cells_m=cells, measured_8t_loaded_s=round(setup + prove, 1),
                         converted_16t_s=round(conv, 1), model_with_measured_cells=model))
    return rows


if __name__ == "__main__":
    res = dict(scenarios=SC, calibration=calibration(), saved=run("greedy.json"), s1_overlay=run("overlay.json"))
    json.dump(res, open(os.path.join(HERE, "timemodel.json"), "w"), indent=1)
    for c in res["calibration"]: print(c, file=sys.stderr)
