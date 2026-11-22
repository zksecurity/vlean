#!/usr/bin/env python3
"""Join a bounded rerun's coverage and K layouts. Never substitute old sizes."""
import collections
from datetime import datetime, timezone
import gzip
import json
import math
from pathlib import Path
import sys
import statistics

HERE = Path(__file__).resolve().parent
LIMITS = (30, 64, 128, 192, 256, 512)
CALLS = ("k_infer_call", "k_whnf_core_call", "k_whnf_call", "k_is_def_eq_core_call")
P = 2013265921


def read_lines(path):
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as f:
        for line in f:
            if line.endswith("\n"):
                yield json.loads(line)


def percentiles(values):
    values = sorted(values)
    if not values:
        return {}
    return {str(q): values[math.ceil(q * len(values))-1] for q in (.5, .9, .99, .999, 1)}


def write_gzip(path, values):
    with path.open("wb") as f, gzip.GzipFile(filename="", fileobj=f, mode="wb", mtime=0) as z:
        for r in values:
            z.write((json.dumps(r, separators=(",", ":"), ensure_ascii=False)+"\n").encode())


def row_families(counts):
    result = collections.Counter()
    for name,n in counts.items():
        if name.startswith(("inst-", "linst-", "linsta-", "linstl-", "abs-")):
            kind = "substitution and abstraction"
        elif name.startswith(("red-", "defeq-")):
            kind = "reduction and equality"
        elif name.startswith(("spine-", "get-", "concat-", "apps-", "fvb-", "max-")):
            kind = "structural premises"
        elif name.startswith(("check-", "infer-")):
            kind = "typing"
        elif name.startswith(("lvl", "leq", "simp-")):
            kind = "universe comparisons"
        elif name.startswith(("adm-", "admit-", "nested-", "ind-", "ctor-", "rec-")):
            kind = "declaration and inductive admission"
        elif name.startswith(("nat-", "string-")):
            kind = "literal witnesses"
        else:
            kind = name
        result[kind] += n
    return result


def population_checks(recorded):
    ratios, extra_iotas, high = [], [], []
    families = collections.Counter()
    retained = port = both_zero = 0
    for u in recorded:
        i = u["index"]
        a = sum(n for k,n in u["rule_counts"].items() if k == "red-iota" or k.startswith("red-iota-"))
        b = u["port_counts"].get("iota", 0)
        retained += a
        port += b
        if b:
            ratios.append((a/b, i, a, b))
        elif a:
            extra_iotas.append((i, a))
        else:
            both_zero += 1
        if u["port_steps"] and u["rule_rows"] > 20*u["port_steps"]:
            high.append(i)
            families[u["outside_band"]["leading_rule_families"][0][0]] += 1
    return dict(port_iota_events=port, retained_iota_rules=retained, positive_port_units=len(ratios),
                both_zero_units=both_zero, positive_witness_zero_port=extra_iotas,
                largest_finite_ratios=[dict(ratio=a,index=i,retained=x,port=y)
                                       for a,i,x,y in sorted(ratios,reverse=True)[:10]],
                rows_per_call_above_20=high, leading_families_above_20=families)


def main(raw, out):
    out.mkdir(parents=True, exist_ok=True)
    rows = {}
    first = {}
    for name in ("pass1", "pass1-resume", "pass2"):
        path = raw / name / "scan/units.ndjson"
        if not path.exists():
            continue
        for r in read_lines(path):
            i = r["index"]
            if name.startswith("pass1"):
                first[i] = [r["class"], r["sub_class"], r.get("phase")]
            rows[i] = r
    failure_path = raw / "trace-failures.json"
    failures = json.loads(failure_path.read_text()) if failure_path.exists() else {}
    costs = {}
    cost_files = sorted((raw / "cost").glob("*.ndjson"))
    for path in cost_files:
        for r in read_lines(path):
            if "cert" in r:
                r.pop("tables", None)
                i = int(Path(r["cert"]).name.split(".")[0])
                assert rows[i]["class"] == "ok" and rows[i]["rule_rows"] == r["rule_rows"], i
                assert rows[i]["store_rows"]["expressions"] == r["expressions"], i
                costs[i] = r
    old = {r["index"]: r for r in read_lines(HERE / "units.ndjson.gz")}
    with gzip.open(HERE.parent / "judgment-split/syntactic-dependencies.json.gz", "rt") as f:
        graph = dict(json.load(f)["units"])
    blocked = {}
    units = []
    memory = {}
    for i, before in sorted(old.items()):
        r = rows.get(i, {})
        success = r.get("class") == "ok"
        c = costs.get(i, {})
        cells = c.get("padded_cells")
        limits_ok = (0 < c["stacked_width"] <= 2048 and c["tallest_height"] <= 1 << 24
                     and c["lifted_interactions"] < P and not c["violated_height_constraints"]) if c else None
        mib = 1700 + math.ceil(cells * 112 / 1048576) if cells else None
        deps = sorted(set(graph[i]).union(r.get("replayed_dependencies", [])))
        assert all(0 <= d < i for d in deps), (i, deps)
        missing = {x for d in deps for x in blocked[d]}
        if not success:
            missing.add(i)
        blocked[i] = missing
        local = mib if limits_ok else math.inf
        memory[i] = max([local]+[memory[d] for d in deps])
        steps = sum(r.get("port_counts", {}).get(k, 0) for k in CALLS)
        rr = r.get("rule_rows") if success else None
        count = r.get("rule_counts", {})
        if success:
            assert sum(count.values()) == rr
        u = dict(index=i, name=before["name"], members=before["members"], kind=before["kind"],
                 recorder_class=r.get("class", "not-attempted"), sub_class=r.get("sub_class", "not-attempted"),
                 phase=r.get("phase"), reason=r.get("reason"), pass1=first.get(i),
                 replay="matched importer cores" if success else None, layout_failure=failures.get(str(i)),
                 rule_rows=rr, store_rows=r.get("store_rows"), record_seconds=r.get("wall_seconds"),
                 emit_seconds=r.get("emit_seconds"), sampled_peak_private_kib=r.get("sampled_peak_private_kib"),
                 peak_worker_charge_bytes=r.get("peak_worker_charge_bytes"), port_steps=steps,
                 rows_per_step=round(rr/steps, 3) if steps and success else None,
                 port_counts=r.get("port_counts"), rule_counts=count,
                 dependencies=deps, padded_cells=cells, estimated_k_mib=mib,
                 ceilings_ok=limits_ok, stacked_width=c.get("stacked_width"),
                 stacked_cells=c["stacked_width"]*(1<<24) if c.get("stacked_width",0)>0 else None,
                 max_table_rows=c.get("tallest_height"), tallest_table=c.get("tallest_table"),
                 lifted_interactions=c.get("lifted_interactions"),
                 violated_constraints=c.get("violated_height_constraints"),
                 closure_mib=memory[i] if math.isfinite(memory[i]) else None)
        if success and (not steps or not 4 <= rr/steps <= 8):
            leading = row_families(count).most_common(2)
            calls = {k:r["port_counts"].get(k,0) for k in CALLS}
            visits = r["port_counts"].get("replace_nodes_visited",0)
            if not steps:
                explanation = ("Admission emitted catalogue witnesses without entering any of the "
                               "four counted decision routines.")
            elif rr < 4*steps:
                call = max(calls, key=calls.get)
                explanation = (f"{calls[call]} of {steps} port calls were {call}. Calls include "
                               "cache lookups and reflexive comparisons. The recorder retains a "
                               "shared witness once and can omit an identical-id premise.")
            else:
                family, n = leading[0]
                explanation = (f"{n} of {rr} rows supply {family} at catalogue granularity. "
                               f"The denominator contains {steps} decision calls and excludes "
                               f"{visits} term visits in substitution and abstraction.")
            u["outside_band"] = dict(explanation=explanation, leading_rule_families=leading,
                leading_rules=sorted(count.items(),key=lambda kv:-kv[1])[:3], calls=calls)
        units.append(u)
    # Fit missing layouts strictly from fresh measurements, with separate
    # populations for the fixed cost of small traces and larger declarations.
    regressions = {}
    for large in (False, True):
        sample = [(math.log(u["rule_rows"]), math.log(u["padded_cells"])) for u in units
                  if u["padded_cells"] and (u["rule_rows"]>100000) == large]
        if len({x for x,_ in sample}) < 2:
            continue
        mx,my = map(statistics.fmean,zip(*sample))
        b = sum((x-mx)*(y-my) for x,y in sample)/sum((x-mx)**2 for x,y in sample)
        a = my-b*mx
        residual = max(y-(a+b*x) for x,y in sample)
        regressions[large] = dict(n=len(sample), intercept=a, slope=b, max_log_residual=residual)
    model_memory = {}
    upper_memory = {}
    for u in units:
        n,i = u["rule_rows"],u["index"]
        cells = u["padded_cells"]
        if n and cells is None and u["layout_failure"] is None and (fit := regressions.get(n>100000)):
            y = fit["intercept"]+fit["slope"]*math.log(n)
            u["modeled_cells"] = math.ceil(math.exp(y))
            u["max_residual_cells"] = math.ceil(math.exp(y+fit["max_log_residual"]))
            cells = u["modeled_cells"]
        u["modeled_local_mib"] = 1700 + math.ceil(cells*112/1048576) if cells else None
        m = u["modeled_local_mib"] if cells and u["ceilings_ok"] is not False else math.inf
        model_memory[i] = max([m]+[model_memory[d] for d in u["dependencies"]])
        u["modeled_closure_mib"] = model_memory[i] if math.isfinite(model_memory[i]) else None
        upper_cells = u.get("max_residual_cells", cells)
        upper = 1700 + math.ceil(upper_cells*112/1048576) if upper_cells else math.inf
        if u["ceilings_ok"] is False:
            upper = math.inf
        upper_memory[i] = max([upper]+[upper_memory[d] for d in u["dependencies"]])
        u["upper_local_mib"] = upper if math.isfinite(upper) else None
        u["upper_closure_mib"] = upper_memory[i] if math.isfinite(upper_memory[i]) else None
    write_gzip(out / "units.ndjson.gz", units)
    def ram_table(mib_per_unit):
        table = []
        for budget in LIMITS:
            limit = budget * mib_per_unit
            local = [u for u in units if u["ceilings_ok"] and u["estimated_k_mib"] <= limit]
            closed = [u for u in local if memory[u["index"]] <= limit]
            modeled = [u for u in units if u["modeled_local_mib"] is not None
                       and u["modeled_local_mib"] <= limit and u["ceilings_ok"] is not False]
            largest = max(local, key=lambda u: u["padded_cells"], default={})
            largest_model = max(modeled, key=lambda u: u["modeled_local_mib"], default={})
            table.append(dict(budget=budget, units=len(local), names=sum(u["members"] for u in local),
                              closed_names=sum(u["members"] for u in closed), largest=largest.get("index"),
                              local_over_budget=[u["index"] for u in units if u["ceilings_ok"]
                                                 and u["estimated_k_mib"] > limit],
                              modeled_units=len(modeled), modeled_names=sum(u["members"] for u in modeled),
                              largest_modeled=largest_model.get("index"),
                              modeled_closed_names=sum(u["members"] for u in modeled
                                                       if model_memory[u["index"]] <= limit)))
        return table
    order = sorted((u for u in units if u["padded_cells"]), key=lambda u: -u["padded_cells"])
    recorded = [u for u in units if u["rule_rows"] is not None]
    closed_names = sorted((u["closure_mib"], u["members"]) for u in units if u["closure_mib"] is not None)
    names = sum(n for _, n in closed_names)
    thresholds = {}
    for q in (.99, .999, 1):
        acc = 0
        for mib, n in closed_names:
            acc += n
            if acc >= math.ceil(q*names):
                thresholds[str(q)] = mib
                break
    # A name may fit alone and still have an unrecorded dependency. Give
    # the local and transitively recordable populations separate denominators.
    def model_threshold(column):
        values = sorted((u[column],u["members"]) for u in units
                        if u[column] is not None and u["ceilings_ok"] is not False)
        total = sum(n for _,n in values)
        thresholds = {}
        for q in (.99,.999,1):
            acc = 0
            for mib,n in values:
                acc += n
                if acc >= math.ceil(total*q):
                    thresholds[str(q)] = mib
                    break
        return dict(names=total, mib=thresholds)
    # Include the unit itself when listing names that require a missing unit.
    reasons = collections.defaultdict(list)
    for u in units:
        for b in blocked[u["index"]]:
            reasons[b].append(u["index"])
    names_file = HERE.parent / "certificate-reuse/init-units.ndjson.gz"
    members = {r["index"]:r["members"] for r in read_lines(names_file)}
    write_gzip(out / "blocked.ndjson.gz", (dict(index=i, name=units[i]["name"],
        sub_class=units[i]["sub_class"], phase=units[i]["phase"], reason=units[i]["reason"],
        required_by=ds, blocked_names=[n for d in ds for n in members[d]])
        for i, ds in sorted(reasons.items())))
    scaling = {}
    for cutoff in (0, 1000, 100000):
        pairs = [(u["rule_rows"],u["port_steps"]) for u in recorded
                 if u["port_steps"] and u["rule_rows"] >= cutoff]
        if not pairs:
            continue
        ratio = sorted(n/k for n,k in pairs)
        x,y = zip(*((math.log(n),math.log(k)) for n,k in pairs))
        scaling[cutoff] = dict(units=len(ratio), within_4_to_8=sum(4<=r<=8 for r in ratio),
                               p10=ratio[math.ceil(.1*len(ratio))-1],
                               median=statistics.median(ratio), p90=ratio[math.ceil(.9*len(ratio))-1],
                               log_correlation=statistics.correlation(x,y)
                               if len(set(x))>1 and len(set(y))>1 else None)
    paired = [(u["rule_rows"],old[u["index"]]["rule_rows"],u["index"]) for u in recorded
              if old[u["index"]]["rule_rows"] is not None]
    comparison = dict(units=len(paired), after_total=sum(n for n,b,i in paired),
                      before_total=sum(b for n,b,i in paired),
                      smaller=sum(n<b for n,b,i in paired), equal=sum(n==b for n,b,i in paired),
                      larger=sum(n>b for n,b,i in paired),
                      largest_increases=[i for n,b,i in sorted(paired,key=lambda t:t[1]-t[0])[:10]])
    comparison["by_baseline_source"] = {}
    for reused,label in ((False,"first_census"),(True,"reused_first_pass")):
        group = [(n,b) for n,b,i in paired if (old[i]["rows_source"] == "reused first pass") == reused]
        comparison["by_baseline_source"][label] = dict(units=len(group),
            before_total=sum(b for _,b in group), after_total=sum(n for n,_ in group))
    summary = dict(call_scaling=scaling, paired_comparison=comparison, log_fits=regressions, recorded=len(recorded), costed=len(order), total=len(units),
                   ram=ram_table(1024), decimal_ram=ram_table(10**9/2**20),
                   closure_threshold_mib=thresholds, measured_closure_names=names,
                   measured_local_thresholds=model_threshold("estimated_k_mib"),
                   local_thresholds=model_threshold("modeled_local_mib"),
                   closed_thresholds=model_threshold("modeled_closure_mib"),
                   upper_local_thresholds=model_threshold("upper_local_mib"),
                   upper_closed_thresholds=model_threshold("upper_closure_mib"),
                   recordable_names=sum(u["members"] for u in recorded),
                   ceiling_failures=[u["index"] for u in recorded if u["ceilings_ok"] is False],
                   failed_layouts=[u["index"] for u in recorded if u["layout_failure"]],
                   largest_by_rows=max(recorded, key=lambda u:u["rule_rows"])["index"] if recorded else None,
                   top30=[u["index"] for u in order[:30]],
                   top30_by_rows=[u["index"] for u in sorted(recorded, key=lambda u: -u["rule_rows"])[:30]],
                   unrecorded=[u["index"] for u in units if u["rule_rows"] is None],
                   cost_unmeasured=[u["index"] for u in recorded if not u["padded_cells"]],
                   total_rule_rows=sum(u["rule_rows"] for u in recorded),
                   total_cells=sum(u["padded_cells"] for u in order),
                   store_rows=percentiles(sum(u["store_rows"].values()) for u in recorded),
                   elapsed_per_request=percentiles(u["record_seconds"] for u in recorded),
                   worker_peak_bytes=percentiles(u["peak_worker_charge_bytes"] for u in recorded
                                                 if u["peak_worker_charge_bytes"] is not None),
                   rule_rows=percentiles(u["rule_rows"] for u in recorded),
                   cells=percentiles(u["padded_cells"] for u in order),
                   rows_per_step=percentiles(u["rows_per_step"] for u in recorded if u["rows_per_step"] is not None))
    (out / "summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    (out / "population-checks.json").write_text(json.dumps(population_checks(recorded), indent=2)+"\n")
    # Retain individual AIR heights for the two published rankings. A second
    # streaming pass avoids holding the table vectors for all of Init in RAM.
    ranked = set(summary["top30"]) | set(summary["top30_by_rows"])
    layouts = {}
    for path in cost_files:
        for r in read_lines(path):
            if "cert" not in r:
                continue
            i = int(Path(r["cert"]).name.split(".")[0])
            if i not in ranked:
                continue
            tables = r["tables"]
            assert sum(h*w for _,h,w,_ in tables) == r["padded_cells"]
            assert max(h for _,h,_,_ in tables) == r["tallest_height"]
            assert sum(max(16,h)*n for _,h,_,n in tables) == r["lifted_interactions"]
            layouts[i] = dict(index=i, name=units[i]["name"], tables=tables)
    assert layouts.keys() == ranked & costs.keys()
    write_gzip(out / "largest-layouts.ndjson.gz", (layouts[i] for i in sorted(layouts)))
    remaining = raw / "remaining.json"
    if remaining.exists():
        runs = {}
        for path in sorted(raw.glob("pass*/scan/summary.json")):
            scan = json.loads(path.read_text())
            runs[path.parents[1].name] = {k:scan[k] for k in (
                "commit", "dirty", "command", "input_sha256", "units", "unit_classes", "sub_classes",
                "wall_seconds", "load_seconds", "workers", "caps", "peak_memory_bytes", "memory_method")}
        finished = datetime.fromtimestamp(remaining.stat().st_mtime, tz=timezone.utc)
        metadata = dict(recording_passes=runs, remaining=json.loads(remaining.read_text()),
                        trace_failures=failures, layouts=len(costs),
                        completion_utc_from_remaining_file=finished.isoformat())
        (out / "run.json").write_text(json.dumps(metadata, indent=2)+"\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
