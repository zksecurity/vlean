#!/usr/bin/env python3
"""Print G7 report tables from the compact census and the native timing log."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGETS = (210, 2715, 6315, 3657, 3679, 4055, 4213, 4232, 4280, 26605, 7993,
           21384, 25284, 29513, 29510, 22756, 3999, 4006, 42535, 4400, 4411, 4414)


def stream(path):
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as src:
        yield from map(json.loads, src)


def indexed(path):
    return {r["index"]: r for r in stream(path)}


def number(value):
    return f"{value:,}" if value is not None else "—"


def table(headers, records):
    print("| " + " | ".join(headers) + " |")
    print("|" + "|".join("---" for _ in headers) + "|")
    for record in records:
        print("| " + " | ".join(str(x) for x in record) + " |")
    print()


def forecasts(data):
    g7 = json.loads((data / "count.json").read_text())
    g6 = json.loads((HERE.parent / "judgment-split/count.json").read_text())
    def interval(point, bounds, decimals=0):
        return f"{point:,.{decimals}f} ({bounds[0]:,.{decimals}f}–{bounds[1]:,.{decimals}f})"
    def coverage(label, r):
        uniform = r["uniform_prior_sensitivity"]
        return (label, number(r["evidenced"]), number(r["modeled_with_measured_blockers"]),
                interval(r["projected"], r["conditional_95_predictive_interval"]),
                interval(uniform["median"], uniform["interval"]), number(r["actually_proved_joined_init"]))
    print("### Strict coverage and modeled proof cost\n")
    table(("Run", "Evidence floor", "Model", "Jeffreys median (95%)", "Uniform median (95%)", "Actually proved"),
          [coverage("G6",g6),coverage("G7",g7)])

    before = g6["projected_cost"]
    bootstrap = before["stratified_donor_bootstrap"]
    def before_hours(point, kind):
        h = bootstrap["hours"][kind]
        return interval(before[point], [h["second"],h["penultimate"]], 1)
    rows = [("G6 · 10 GiB / 250k rows", number(before["logical_batches"]),
             interval(before["proofs"], [bootstrap["proofs"]["minimum"],bootstrap["proofs"]["maximum"]]),
             before_hours("proving_hours","proving_hours"), before_hours("planning_and_pipeline_hours","end_to_end_hours"))]
    point = g7["cost"]
    rows.append(("G7 · 10 GiB / 250k rows", number(point["logical_batches"]),
                 interval(point["proofs"],g7["proof_count_range"]),
                 interval(point["proving_hours"],g7["proving_hours_range"],1),
                 interval(point["end_to_end_hours"],g7["end_to_end_range"],1)))
    high = g7["decimal_192gb_cost"]
    rows.append((f"G7 · 192 GB / {g7['projected']:,} names (unvalidated)", high["logical_batches"],
                 "150–270", "11–19", "19–28"))
    reachable = g7["decimal_192gb_all_reachable"]
    all_cost = reachable["cost"]
    rows.append((f"G7 · 192 GB / all {reachable['names']:,} reachable names (unvalidated point model)",
                 all_cost["logical_batches"], all_cost["proofs"], f"{all_cost['proving_hours']:.1f}",
                 f"{all_cost['end_to_end_hours']:.1f}"))
    table(("Scenario", "Logical batches", "Proofs", "Proof-hours", "End-to-end hours"), rows)
    print("The independent verifier's ranges for the 192 GB projected-population scenario "
          "include sensitivity to charging the sum of the members’ cells. "
          "The 30 population draws in count.json vary split outcomes under fixed packing assumptions. "
          "[G6 count](../judgment-split/count.json), [G7 model outputs](g7/count.json).\n")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=HERE / "g7")
    parser.add_argument("--names", type=int, metavar="GB", help="list each locally fitting name at this decimal capacity")
    parser.add_argument("--closed", action="store_true", help="require all dependencies to fit")
    parser.add_argument("--blocked", action="store_true", help="with --names, list blocked names and the units responsible")
    parser.add_argument("--modeled", action="store_true", help="include extrapolated layouts")
    parser.add_argument("--forecast", action="store_true", help="print strict counts and cost scenarios")
    args = parser.parse_args()
    if args.blocked and args.names is None:
        parser.error("--blocked requires --names GB")
    data = args.data
    if args.forecast:
        forecasts(data)
        return
    units = indexed(data / "units.ndjson.gz")
    if args.names is not None:
        field = "modeled_local_mib" if args.modeled else "estimated_k_mib"
        blockers = {}
        for i,u in sorted(units.items()):
            problem = None
            if u["rule_rows"] is None:
                problem = "unrecorded"
            elif u["ceilings_ok"] is False:
                problem = "key ceiling"
            elif u[field] is None:
                problem = "layout failed" if u["layout_failure"] else "layout unmeasured"
            elif u[field]*2**20 > args.names*10**9:
                problem = "RAM"
            causes = {(i,problem)} if problem else set()
            if args.closed:
                for dep in u["dependencies"]:
                    causes.update(blockers[dep])
            blockers[i] = causes
        for r in stream(HERE.parent / "certificate-reuse/init-units.ndjson.gz"):
            causes = blockers[r["index"]]
            if bool(causes) != args.blocked:
                continue
            reason = "\t" + ", ".join(f"{i} ({why})" for i,why in sorted(causes)) if causes else ""
            for name in r["members"]:
                print(f"{r['index']}\t{name}{reason}")
        return

    s = json.loads((data / "summary.json").read_text())
    native = indexed(data / "native.ndjson")
    before = indexed(HERE / "units.ndjson.gz")
    print("### Distribution of measured work\n")
    table(("Percentile", "Rule rows", "Store rows", "Padded cells", "Record seconds",
           "Worker peak MiB", "Rule rows per port call"),
          ((q, number(s["rule_rows"].get(k)), number(s["store_rows"].get(k)), number(s["cells"].get(k)),
            number(s["elapsed_per_request"].get(k)), f"{s['worker_peak_bytes'][k]/2**20:,.1f}"
            if k in s["worker_peak_bytes"] else "—", number(s["rows_per_step"].get(k)))
           for k,q in (("0.5","50%"),("0.9","90%"),("0.99","99%"),("0.999","99.9%"),("1","Maximum"))))
    print("Each column is ranked independently. Store rows sum the individual stores in each certificate. "
          "Recording time includes replay. Peak worker memory is cgroup charge including cache. "
          "These percentiles cover successful requests.\n")
    print("### Before and after for the diagnosed declarations\n")
    print("The port denominator counts calls to infer, whnf, whnf_core and is_def_eq_core. "
          "Native milliseconds are the median of seven admissions under fresh theorem names in "
          "the imported Init environment. The harness reuses each declaration's levels, type and value. "
          "Import and harness startup are outside the timed calls. A dagger marks before rows reused "
          "from the historical first-pass scan. Other numeric before rows were recorded during "
          "the first census. Every numeric G7 row count is a fresh recording.\n")
    def comparison(i):
        old,u = before[i],units[i]
        timing = native.get(i, {}).get("median_ms")
        previous = number(old["rule_rows"]) if old["rule_rows"] is not None else old["recorder_sub_class"]
        if old["rows_source"] == "reused first pass":
            previous += " †"
        return (i, previous,
                number(u["rule_rows"]), number(u["port_steps"]), number(u["rows_per_step"]),
                f"{timing:.2f}" if timing else "—",
                f"{u['rule_rows']/timing:,.0f}" if timing and u["rule_rows"] else "—")
    table(("Unit","Before rows","G7 rows","Port calls","Rows/call","Native ms","Rows/ms"),
          map(comparison,TARGETS))

    print("### Largest single-unit traces\n")
    print("The table includes the top 30 by measured cells and any additional units among the top 30 "
          "by rule rows. "
          "Stacked cells equal the measured stacked width times 2²⁴, bounded by 2³⁵. The row column gives "
          "the tallest individual AIR. The final column includes all VK height constraints. "
          "The [per-AIR layouts](g7/largest-layouts.ndjson.gz) give AIR index, padded rows, "
          "width and interactions per row for each present table.\n")
    rank_cells = {i:k for k,i in enumerate(s["top30"],1)}
    rank_rows = {i:k for k,i in enumerate(s["top30_by_rows"],1)}
    def largest(i):
        u = units[i]
        timing = native.get(i,{}).get("median_ms")
        return (rank_cells.get(i,"—"), rank_rows.get(i,"—"), f"{i} `{u['name']}`",
                number(u["rule_rows"]), number(u["padded_cells"]),
                f"{timing:.2f}" if timing else "—",
                f"{u['rule_rows']/timing:,.0f}" if timing else "—",
                number(u["stacked_cells"]), number(u["max_table_rows"]), number(u["lifted_interactions"]),
                {True:"pass",False:"exceeds",None:"unknown"}[u["ceilings_ok"]])
    table(("Cell rank","Row rank","Unit and declaration","Rule rows","Cells","Native ms","Rows/ms",
           "Stacked cells","Max rows","Interactions","Key fits"),
          map(largest, dict.fromkeys([*rank_cells,*rank_rows])))

    print("### RAM and dependency closure\n")
    partial = bool(s["cost_unmeasured"])
    for key,label in [("decimal_ram","Decimal GB"),("ram","Binary GiB")]:
        headers = [label, "Largest by cells", "Largest by rule rows", "Units", "Local names", "Closed names"]
        fields = ["units","names","closed_names"]
        if partial:
            headers.extend(["Modeled units", "Modeled names", "Modeled closed names"])
            fields.extend(["modeled_units", "modeled_names", "modeled_closed_names"])
        output = []
        for r in s[key]:
            capacity = r["budget"] * (10**9 if key == "decimal_ram" else 2**30)
            eligible = (u for u in units.values() if u["ceilings_ok"] and u["estimated_k_mib"]*2**20 <= capacity)
            largest_rows = max(eligible, key=lambda u:u["rule_rows"], default={}).get("index", "—")
            output.append((r["budget"],r["largest"],largest_rows,*(number(r[f]) for f in fields)))
        table(headers, output)
    if partial:
        print("Modeled columns include unvisited layouts estimated by the G7 regression, "
              "conditional on their ceiling checks.\n")
    print("Every RAM estimate uses 1,700 MiB plus 112 bytes per padded cell. "
          "The closed columns require every recorded dependency to fit individually. "
          "The rows and members for any decimal capacity can be enumerated with "
          "`tables-g7.py --names 192`, adding `--closed` and/or `--modeled` as needed. "
          "Add `--blocked` for the complementary names and each unit responsible.\n")
    for tier in s["decimal_ram"]:
        if tier["local_over_budget"]:
            direct = ", ".join(str(i) for i in tier["local_over_budget"])
            print(f"At {tier['budget']} GB the following measured units exceed local RAM. {direct}.\n")
    def threshold(source, population, quantiles):
        def fmt(q):
            v = quantiles.get(q)
            return f"{v/1024:,.2f} / {v*2**20/1e9:,.2f}" if v is not None else "—"
        return (source,number(population),*(fmt(q) for q in ("0.99","0.999","1")))
    quantiles = [threshold("Measured local",s["measured_local_thresholds"]["names"],s["measured_local_thresholds"]["mib"]),
                 threshold("Measured closures",s["measured_closure_names"],s["closure_threshold_mib"])]
    if partial:
        for label,key in (("Modeled local","local_thresholds"),("Modeled closures","closed_thresholds"),
                          ("Maximum-residual local","upper_local_thresholds"),
                          ("Maximum-residual closures","upper_closed_thresholds")):
            quantiles.append(threshold(label,s[key]["names"],s[key]["mib"]))
    table(("Population","Names","99% GiB / GB","99.9% GiB / GB","100% GiB / GB"), quantiles)
    print("### Unrecorded units\n")
    failed = list(stream(data / "blocked.ndjson.gz"))
    if failed:
        table(("Unit and declaration","Phase","Limit or refusal","Affected names including own"),
              ((f"{r['index']} `{r['name']}`", r["phase"] or "unvisited",
                (r["sub_class"] or "not-attempted") + (f" ({r['reason']})" if r["reason"] else ""),
                number(len(r["blocked_names"]))) for r in failed))
        print("Each affected name and its provider index are in "
              "[the compressed blocker ledger](g7/blocked.ndjson.gz).\n")
    else:
        print("Every admission unit produced a certificate and replayed against the pinned importer.\n")
    print("### Rows per decision call\n")
    rows = [u for u in units.values() if u["rule_rows"] is not None]
    outside = [u for u in rows if u.get("outside_band")]
    counts = Counter(u["outside_band"]["leading_rule_families"][0][0] for u in outside
                     if u["outside_band"]["leading_rule_families"])
    print(f"{len(rows)-len(outside):,} of {len(rows):,} recordings are within 4–8 rows per port call. "
          f"For the other {len(outside):,} recordings the per-unit ledger gives the two leading "
          "rule families, three leading rules and the decision-call counts.\n")
    table(("Leading retained row family outside 4–8", "Units"),counts.most_common())


if __name__ == "__main__":
    main()
