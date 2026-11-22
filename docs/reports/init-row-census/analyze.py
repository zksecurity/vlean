#!/usr/bin/env python3
"""Merge the census recordings and K trace costs, and derive the RAM thresholds.

Inputs (all under target/census unless noted):
  pass*/scan/units.ndjson   coverage.py rows (recorder class, rule rows, seconds, sampled peak)
  pass*/costs.ndjson        census_cost rows (padded cells of the unsplit singleton trace)
  docs/reports/certificate-reuse/init-units.ndjson.gz   first-pass rows (reused)
  docs/reports/judgment-split/syntactic-dependencies.json.gz plus measured replay imports
Outputs: units.ndjson.gz (per-unit table) and summary.json in the report directory.
"""
import gzip, json, math, random, statistics, sys
from pathlib import Path

ROOT = Path("/root/vlean")
CENSUS = ROOT/"target/census"
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/"docs/reports/init-row-census"
UNITS = ROOT/"docs/reports/certificate-reuse/init-units.ndjson.gz"
GRAPH = ROOT/"docs/reports/judgment-split/syntactic-dependencies.json.gz"
RESERVE_MIB, BYTES_PER_CELL = 1700, 112
PASSES = ["pass1", "pass1b", "pass2/c*"]   # later passes override earlier ones
GIB = [30, 64, 128, 192, 256, 512]
# Units named in target/g-run/row-anomaly.md (diagnosis of the emission equality order at 8ebaed1).
# A, B and "mem": rows are an emission artefact (prototype: 2.5k-105k rows). C: genuinely large
# (normal rows per native ms), still -41% on 4006 under the prototype. baseline: -32%..-45%
# except 22756 (unchanged).
ANOMALY = {**{i: "A" for i in (3679, 3910)}, **{i: "B" for i in (4055, 4213, 4280)},
           **{i: "mem" for i in (4232, 4312, 3675, 3676, 45316, 3657, 3680, 3686, 3913)},
           **{i: "C" for i in (42535, 3999, 4006)},
           **{i: "baseline" for i in (26605, 7993, 22756, 34333, 13263, 24423)}}
ARTEFACT = {i for i, f in ANOMALY.items() if f in ("A", "B", "mem")}


P = 2013265921


def stacked_width(tables, l_skip, log_stacked):
    """StackedLayout::new width: columns sorted by height, slices of 2^max(log h, l_skip)."""
    cols = sorted(((h, w) for _, h, w, _ in tables), key=lambda t: -t[0])
    col, row, cap = 0, 0, 1 << log_stacked
    for h, w in cols:
        if h > cap:
            return None
        ln = max(h, 1 << l_skip)
        for _ in range(w):
            if row + ln > cap:
                col, row = col+1, 0
            row += ln
    return col+1


def ceilings(c):
    t = c["tables"]
    hmax = max(h for _, h, _, _ in t)
    prod_sw = stacked_width(t, 4, 24)
    test_sw = stacked_width(t, 2, 19)
    lifted2 = sum(max(h, 4)*k for _, h, _, k in t)
    return dict(
        production=dict(params="app_params_with_100_bits_security(24): l_skip 4, stacked height 2^24, w_stack 2048, interactions < p",
                        max_height=hmax, stacked_width=prod_sw, lifted_interactions=c["lifted_interactions"],
                        fits=hmax <= 1 << 24 and prod_sw is not None and prod_sw <= 2048 and c["lifted_interactions"] < P and not c["violated_height_constraints"]),
        brief=dict(params="stacked height 2^19 (l_skip 2), width 4096, interactions < 2^30, rows per table <= 2^24",
                   max_height=hmax, stacked_width=test_sw, lifted_interactions=lifted2,
                   height_fits=hmax <= 1 << 24, stack_fits=test_sw is not None and test_sw <= 4096, interactions_fit=lifted2 < 1 << 30))


def mib(cells):
    return RESERVE_MIB + cells*BYTES_PER_CELL/2**20


def cells_for(gib):
    return (gib*1024-RESERVE_MIB)*2**20/BYTES_PER_CELL


def rows(path):
    return [json.loads(l) for l in path.read_text().splitlines() if l.strip()] if path.exists() else []


first = {u["index"]: u for u in map(json.loads, gzip.open(UNITS, "rt"))}
graph = {i: set(d) for i, d in json.load(gzip.open(GRAPH, "rt"))["units"]}
# Measured replay imports from G4/G6 outcome records, as in --count-strict.
extra = 0
for path in [ROOT/"docs/reports/judgment-split/sample.json.gz", ROOT/"docs/reports/recorder-search/outcomes.json.gz",
             *sorted((ROOT/"docs/reports/judgment-split").glob("unit-*.json"))]:
    d = json.load(gzip.open(path, "rt")) if path.suffix == ".gz" else json.loads(path.read_text())
    d = d.get("units", d) if "units" in d else d
    if "index" in d:
        d = {d["index"]: d}
    for i, o in d.items():
        new = set(o.get("replayed_dependencies", [])) - graph[int(i)]
        extra += len(new)
        graph[int(i)] |= new
assert all(d < i for i, ds in graph.items() for d in ds)

recorded, attempts, costs = {}, {}, {}
DIRS = [d.relative_to(CENSUS).as_posix() for g in PASSES for d in sorted(CENSUS.glob(g))]
for p in DIRS:
    for r in rows(CENSUS/p/"scan/units.ndjson"):
        attempts.setdefault(r["index"], []).append(dict(pass_=p, **{k: r.get(k) for k in (
            "class", "sub_class", "reason", "rule_rows", "wall_seconds", "emit_seconds", "phase",
            "sampled_peak_private_kib", "observed_private_kib")}))
        recorded[r["index"]] = dict(r, pass_=p)
    for c in [c for f in sorted((CENSUS/p).glob("costs*.ndjson")) for c in rows(f)]:
        if "cert" in c:
            costs[int(Path(c["cert"]).name.split(".")[0])] = dict(c, pass_=p)
caps = {p: json.loads((CENSUS/p/"scan/summary.json").read_text())["caps"]
        for p in DIRS if (CENSUS/p/"scan/summary.json").exists()}
selection = json.loads((CENSUS/"selection.json").read_text())
_p2 = [json.loads(l) for l in (CENSUS/"pass2.log").read_text().splitlines() if l.startswith('{"stopped"')]
pass2_remaining = _p2[-1]["remaining"] if _p2 else []

# Re-recorded first-pass units: compare with the saved first pass.
check = []
for i in selection["first_pass_check"]:
    r, f = recorded.get(i), first[i]
    check.append(dict(index=i, ok=r is not None and r["class"] == "ok", rows_equal=r is not None and r.get("rule_rows") == f["rule_rows"],
                      root_equal=r is not None and r.get("export_root") == f["export_root"],
                      old=f["rule_rows"], new=None if r is None else r.get("rule_rows")))
fp_all = [i for i in set(selection["first_pass_check"]) | set(selection["first_pass_largest"]) | set(selection["first_pass_deciles"])]
fp_mismatch = [i for i in fp_all if i in recorded and recorded[i].get("rule_rows") != first[i]["rule_rows"]]

# Rows-to-cells relation on measured units: log cells = a + b log rows (least squares) and envelope.
pairs = [(recorded[i]["rule_rows"], costs[i]["padded_cells"]) for i in costs if i in recorded and recorded[i]["class"] == "ok"]
xs = [math.log(r) for r, _ in pairs]; ys = [math.log(c) for _, c in pairs]
mx, my = statistics.fmean(xs), statistics.fmean(ys)
b = sum((x-mx)*(y-my) for x, y in zip(xs, ys))/sum((x-mx)**2 for x in xs)
a = my-b*mx
res = [y-(a+b*x) for x, y in zip(xs, ys)]
resid_max = max(res)
fp_pairs = [(r, c) for (r, c) in pairs if r <= 33046]
fp_ratio_max = max(c/r for r, c in fp_pairs) if fp_pairs else None
fp_cells_max = max(c for r, c in fp_pairs) if fp_pairs else None
# Separate fit on first-pass-sized units (<= 33,046 rule rows), used to extrapolate reused rows.
fx = [math.log(r) for r, _ in fp_pairs]; fy = [math.log(c) for _, c in fp_pairs]
fmx, fmy = statistics.fmean(fx), statistics.fmean(fy)
fb = sum((x-fmx)*(y-fmy) for x, y in zip(fx, fy))/sum((x-fmx)**2 for x in fx)
fa = fmy-fb*fmx
fres_max = max(y-(fa+fb*x) for x, y in zip(fx, fy))
# Fit on large measured units (>= 100,000 rule rows), used to extrapolate unmeasured large certificates.
big_pairs = [(r, c) for (r, c) in pairs if r >= 100000]
lx = [math.log(r) for r, _ in big_pairs]; ly = [math.log(c) for _, c in big_pairs]
lmx, lmy = statistics.fmean(lx), statistics.fmean(ly)
lb = sum((x-lmx)*(y-lmy) for x, y in zip(lx, ly))/sum((x-lmx)**2 for x in lx)
la = lmy-lb*lmx
lres = sorted(y-(la+lb*x) for x, y in zip(lx, ly))
lres_max = lres[-1]
big_ratio = sorted(c/r for r, c in big_pairs)

table = []
for i in sorted(first):
    f = first[i]
    u = dict(index=i, name=f["name"], kind=f["kind"], members=len(f["members"]), first_pass_class=f["class"],
             first_pass_sub_class=f["sub_class"])
    r = recorded.get(i)
    if r is not None and (r["class"] == "ok" or f["class"] != "ok"):
        u.update(rows_source="measured "+r["pass_"], recorder_class=r["class"], recorder_sub_class=r["sub_class"],
                 rule_rows=r.get("rule_rows"), store_rows=r.get("store_rows"), record_seconds=r.get("wall_seconds"),
                 emit_seconds=r.get("emit_seconds"),
                 recorder_peak_private_mib=round(r["sampled_peak_private_kib"]/1024, 1) if r.get("sampled_peak_private_kib") else None,
                 replay="reference replay accepted, export root and import cores equal the importer's" if r["class"] == "ok" else None,
                 attempts=attempts[i])
    elif f["class"] == "ok":
        u.update(rows_source="reused first pass", recorder_class="ok", recorder_sub_class="ok", rule_rows=f["rule_rows"],
                 store_rows=f["store_rows"], record_seconds=f["wall_seconds"], emit_seconds=f.get("emit_seconds"),
                 recorder_peak_private_mib=None, replay="first-pass replay (historical)")
    else:
        u.update(rows_source="not recorded", recorder_class=None, rule_rows=None)
    c = costs.get(i)
    if c is not None and u["recorder_class"] == "ok":
        u.update(cells_source="measured", padded_cells=c["padded_cells"], expressions=c["expressions"],
                 declaration_imports=c["declaration_imports"], tallest_table=c["tallest_table"], tallest_height=c["tallest_height"],
                 lifted_interactions=c["lifted_interactions"], stacked_width=c["stacked_width"],
                 violated_height_constraints=c["violated_height_constraints"], trace_seconds=c["trace_seconds"],
                 ceilings=ceilings(c),
                 cost_peak_rss_mib=round(c["batch_peak_rss_kib"]/1024) if c.get("batch_size") == 1 and c.get("batch_peak_rss_kib") else None)
    elif u["recorder_class"] == "ok":
        if u["rows_source"] == "reused first pass":
            # Conservative: the largest cells-per-row ratio observed on measured first-pass-sized units.
            u.update(cells_source="extrapolated (first-pass log-log fit plus maximum residual)",
                     padded_cells=math.ceil(math.exp(fa+fb*math.log(u["rule_rows"])+fres_max)))
        else:
            u.update(cells_source="extrapolated (log-log fit on measured units >= 100k rows, plus its maximum residual)",
                     padded_cells=math.ceil(math.exp(la+lb*math.log(u["rule_rows"])+lres_max)))
    if u.get("padded_cells") is not None:
        u["estimated_k_mib"] = round(mib(u["padded_cells"]))
    if i in ANOMALY:
        u["row_anomaly_family"] = ANOMALY[i]
        u["row_anomaly"] = ("emission artefact: rows pending re-measurement with the fixed recorder" if i in ARTEFACT
                            else "named in the row-anomaly diagnosis; rows expected to shrink with the fixed recorder")
    table.append(u)

by = {u["index"]: u for u in table}
UNRECORDED = {u["index"] for u in table if u.get("padded_cells") is None}
PENDING = ARTEFACT | UNRECORDED


def closure_need(pending):
    """Largest K memory over a unit's dependency closure; pending units count as 0 (not blocking)."""
    need = {}
    for i in sorted(by):
        own = 0 if i in pending else by[i].get("estimated_k_mib", math.inf)
        need[i] = max([own]+[need[d] for d in graph[i]])
    return need


need = closure_need(set())
need_b = closure_need(PENDING)
cond = {}
for i in sorted(by):
    cond[i] = i in PENDING or any(cond[d] for d in graph[i])
for u in table:
    u["closure_k_mib"] = None if need[u["index"]] == math.inf else need[u["index"]]
    u["closure_k_mib_pending_set_aside"] = None if need_b[u["index"]] == math.inf else need_b[u["index"]]
    u["closure_contains_pending"] = cond[u["index"]]
names_total = sum(u["members"] for u in table)
assert names_total == 59979


def at(gib, pending=frozenset()):
    lim = gib*1024
    nd = need_b if pending else need
    whole = [u for u in table if u["index"] not in pending and u.get("estimated_k_mib", math.inf) <= lim]
    prov = [u for u in table if nd[u["index"]] <= lim]
    extra = {}
    if pending:
        extra = dict(names_provable_conditional_on_pending=sum(u["members"] for u in prov if cond[u["index"]]),
                     names_provable_without_pending=sum(u["members"] for u in prov if not cond[u["index"]] and u["index"] not in pending))
    blocked_own = [u for u in table if u["index"] not in pending and u.get("estimated_k_mib", math.inf) > lim]
    largest = max(whole, key=lambda u: u["padded_cells"])
    return dict(gib=gib, cell_capacity=int(cells_for(gib)), units_fit_whole=len(whole), names_fit_whole=sum(u["members"] for u in whole),
                names_provable_closed=sum(u["members"] for u in prov), units_provable_closed=len(prov),
                largest_fitting=dict(index=largest["index"], name=largest["name"], rule_rows=largest["rule_rows"], padded_cells=largest["padded_cells"]),
                units_over_ram=sorted(u["index"] for u in blocked_own if u.get("padded_cells") is not None),
                units_unrecorded=sorted(u["index"] for u in blocked_own if u.get("padded_cells") is None),
                names_blocked_by_dependency=sum(u["members"] for u in table if u.get("estimated_k_mib", math.inf) <= lim and nd[u["index"]] > lim),
                **extra)


def quantile_need(q, nd=need):
    s = sorted((nd[u["index"]], u["members"]) for u in table)
    acc, target = 0, q*names_total
    for v, m in s:
        acc += m
        if acc >= target:
            return v
    return math.inf


# Units that block names: for each unrecorded unit, count names whose closure contains it.
rev = {i: set() for i in by}
for i, ds in graph.items():
    for d in ds:
        rev[d].add(i)


def downstream(i):
    seen, stack = {i}, [i]
    while stack:
        for j in rev[stack.pop()]:
            if j not in seen:
                seen.add(j); stack.append(j)
    return seen


unrecorded = [u for u in table if u.get("padded_cells") is None]
blocked = []
for u in unrecorded:
    ds = downstream(u["index"])
    blocked.append(dict(index=u["index"], name=u["name"], members=u["members"], attempts=u.get("attempts"),
                        names_blocked=sum(by[j]["members"] for j in ds)))
measured_ok = [u for u in table if u.get("cells_source") == "measured"]
recorded_ok = [u for u in table if u.get("padded_cells") is not None]


def pct(vals, qs=(0.5, 0.9, 0.99, 0.999, 1.0)):
    s = sorted(vals)
    return {str(q): s[min(len(s)-1, math.ceil(q*len(s))-1)] for q in qs}


top = sorted((u for u in table if u.get("padded_cells") is not None), key=lambda u: -u["padded_cells"])[:30]
summary = dict(
    caps=caps, graph_extra_replayed_edges=extra,
    first_pass_check=dict(n=len(check), recorded_ok=sum(c["ok"] for c in check), rows_equal=sum(c["rows_equal"] for c in check),
                          roots_equal=sum(c["root_equal"] for c in check), mismatches=[c for c in check if not c["rows_equal"]]),
    first_pass_rerecorded=len([i for i in fp_all if i in recorded]), first_pass_row_mismatches=fp_mismatch,
    fit=dict(n=len(pairs), log_a=a, log_b=b, max_log_residual=resid_max, first_pass_sized_n=len(fp_pairs),
             first_pass_max_cells_per_row=fp_ratio_max, first_pass_max_measured_cells=fp_cells_max,
             first_pass_log_a=fa, first_pass_log_b=fb, first_pass_max_log_residual=fres_max,
             median_cells_per_row=statistics.median(c/r for r, c in pairs),
             large_n=len(big_pairs), large_log_a=la, large_log_b=lb, large_max_log_residual=lres_max,
             large_residual_p05_p50_p95=[lres[int(.05*len(lres))], lres[len(lres)//2], lres[int(.95*len(lres))]],
             large_cells_per_row_min_median_max=[big_ratio[0], big_ratio[len(big_ratio)//2], big_ratio[-1]],
             measured_rows_range=[min(r for r, _ in pairs), max(r for r, _ in pairs)],
             measured_cells_range=[min(c for _, c in pairs), max(c for _, c in pairs)]),
    counts=dict(units=len(table), names=names_total, measured_cells=len(measured_ok), with_cells=len(recorded_ok),
                unrecorded_units=len(unrecorded), unrecorded_names=sum(u["members"] for u in unrecorded),
                rows_measured=sum(1 for u in table if u["rows_source"].startswith("measured")),
                rows_reused=sum(1 for u in table if u["rows_source"] == "reused first pass")),
    rule_rows_percentiles=pct([u["rule_rows"] for u in recorded_ok]),
    padded_cells_percentiles=pct([u["padded_cells"] for u in recorded_ok]),
    capped_rule_rows_percentiles=pct([u["rule_rows"] for u in recorded_ok if u["first_pass_class"] != "ok"]),
    capped_padded_cells_percentiles=pct([u["padded_cells"] for u in recorded_ok if u["first_pass_class"] != "ok"]),
    max_rule_rows=max(recorded_ok, key=lambda u: u["rule_rows"])["index"],
    max_padded_cells=top[0]["index"],
    thresholds=[at(g) for g in GIB],
    thresholds_pending_set_aside=[at(g, PENDING) for g in GIB],
    pending=dict(artefact=sorted(ARTEFACT), unrecorded=sorted(UNRECORDED),
                 names_in_pending_units=sum(by[i]["members"] for i in PENDING),
                 names_whose_closure_contains_pending=sum(u["members"] for u in table if cond[u["index"]])),
    ram_all_recordable_mib_pending_set_aside=max(u["estimated_k_mib"] for u in recorded_ok if u["index"] not in PENDING),
    largest_not_pending=max((u for u in recorded_ok if u["index"] not in PENDING), key=lambda u: u["padded_cells"])["index"],
    ram_99_names_mib_pending_set_aside=quantile_need(0.99, need_b), ram_999_names_mib_pending_set_aside=quantile_need(0.999, need_b),
    pass2_not_attempted=pass2_remaining,
    pass2_attempted={str(i): attempts[i][-1] for i in sorted(attempts) if any(a["pass_"].startswith("pass2") for a in attempts[i])},
    ram_all_recordable_mib=max(u["estimated_k_mib"] for u in recorded_ok),
    ram_99_names_mib=quantile_need(0.99), ram_999_names_mib=quantile_need(0.999),
    names_provable_with_unbounded_ram=sum(u["members"] for u in table if need[u["index"]] < math.inf),
    top30_pending_set_aside=[u["index"] for u in sorted((u for u in recorded_ok if u["index"] not in PENDING), key=lambda u: -u["padded_cells"])[:30]],
    top30=[{k: u.get(k) for k in ("row_anomaly_family", "index", "name", "kind", "members", "rule_rows", "store_rows", "padded_cells", "cells_source",
                                   "estimated_k_mib", "tallest_table", "tallest_height", "lifted_interactions", "stacked_width",
                                   "violated_height_constraints", "ceilings", "record_seconds", "recorder_peak_private_mib", "cost_peak_rss_mib",
                                   "rows_source", "closure_k_mib")} for u in top],
    blocked=sorted(blocked, key=lambda b: -b["names_blocked"]),
)
OUT.mkdir(parents=True, exist_ok=True)
with gzip.open(OUT/"units.ndjson.gz", "wt", compresslevel=9) as f:
    for u in table:
        f.write(json.dumps(u, separators=(",", ":"))+"\n")
(OUT/"summary.json").write_text(json.dumps(summary, indent=1, default=str)+"\n")
print(json.dumps({k: summary[k] for k in ("counts", "first_pass_check", "fit", "ram_all_recordable_mib", "ram_99_names_mib", "ram_999_names_mib")}, indent=1, default=str))
