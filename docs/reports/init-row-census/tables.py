#!/usr/bin/env python3
"""Print the Markdown tables of report.md from summary.json and units.ndjson.gz."""
import gzip, json, sys
from pathlib import Path

D = Path(sys.argv[1])
s = json.loads((D/"summary.json").read_text())
units = [json.loads(l) for l in gzip.open(D/"units.ndjson.gz", "rt")]
by = {u["index"]: u for u in units}


def g(m):
    return f"{m/1024:,.1f}"


print("### Thresholds\n")
print("| Prover RAM (GiB) | K cell capacity | Largest unit that fits whole (rows / cells) | Units fit whole | Names fit whole | Names provable after dependency closure | Units over RAM (measured or extrapolated cells) | Units never recorded | Names blocked only by a dependency |")
print("|---:|---:|---|---:|---:|---:|---:|---:|---:|")
for t in s["thresholds"]:
    L = t["largest_fitting"]
    print(f"| {t['gib']} | {t['cell_capacity']:,} | {L['index']} ({L['rule_rows']:,} / {L['padded_cells']:,}) | {t['units_fit_whole']:,} | {t['names_fit_whole']:,} | {t['names_provable_closed']:,} | {len(t['units_over_ram'])} | {len(t['units_unrecorded'])} | {t['names_blocked_by_dependency']:,} |")
print("\n### Thresholds with the artefact units and all unrecorded units set aside as pending (treated as non-blocking)\n")
print("| Prover RAM (GiB) | Largest non-pending unit that fits whole (rows / cells) | Non-pending units fit whole | Names provable after closure | of which depend on a pending unit | Names provable with no pending unit in the closure | Non-pending units over RAM |")
print("|---:|---|---:|---:|---:|---:|---:|")
for t in s["thresholds_pending_set_aside"]:
    L = t["largest_fitting"]
    print(f"| {t['gib']} | {L['index']} ({L['rule_rows']:,} / {L['padded_cells']:,}) | {t['units_fit_whole']:,} | {t['names_provable_closed']:,} | {t['names_provable_conditional_on_pending']:,} | {t['names_provable_without_pending']:,} | {len(t['units_over_ram'])} |")
print("\n### Largest 30 units by padded cells\n")
print("| # | Unit | Anomaly family | Name | Rule rows | Expressions | Padded cells | Cells | Est. K GiB | Tallest table (height) | Lifted interactions (l_skip 4) | Prod. key fits | 2^19×4096 stack fits | <2^30 interactions | Record s | Recorder peak MiB | Trace-gen peak MiB | Source |")
print("|---:|---:|---|---|---:|---:|---:|---|---:|---|---:|---|---|---|---:|---:|---:|---|")
for k, u in enumerate(s["top30"], 1):
    c = u.get("ceilings") or {}
    pr, br = c.get("production", {}), c.get("brief", {})
    full = by[u["index"]]
    name = u["name"] if len(u["name"]) < 60 else u["name"][:28]+"…"+u["name"][-28:]
    print(f"| {k} | {u['index']} | {u.get('row_anomaly_family') or '–'} | `{name}` | {u['rule_rows']:,} | {full.get('expressions') or '–'} | {u['padded_cells']:,} | {'measured' if u['cells_source']=='measured' else 'extrapolated'} | {g(u['estimated_k_mib'])} | "
          f"{u.get('tallest_table') or '–'} ({u.get('tallest_height') or '–'}) | {u.get('lifted_interactions') or '–'} | {pr.get('fits','–')} | "
          f"{br.get('stack_fits','–')} (h {br.get('max_height','–')}, w {br.get('stacked_width','–')}) | {br.get('interactions_fit','–')} | "
          f"{u.get('record_seconds') and round(u['record_seconds'],1)} | {u.get('recorder_peak_private_mib')} | {u.get('cost_peak_rss_mib') or '–'} | {u['rows_source']} |")
print("\n### Units not recorded\n")
print("| Unit | Name | Members | Names blocked (unit and downstream) | Attempts (pass: limit after s, peak private MiB) |")
print("|---:|---|---:|---:|---|")
for b in s["blocked"]:
    att = "; ".join(f"{a['pass_']}: {a['sub_class']} after {round(a['wall_seconds'] or 0)} s, {round((a.get('observed_private_kib') or a.get('sampled_peak_private_kib') or 0)/1024)} MiB" for a in (b.get("attempts") or []))
    print(f"| {b['index']} | `{b['name']}` | {b['members']} | {b['names_blocked']:,} | {att} |")
