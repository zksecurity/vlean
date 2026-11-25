#!/usr/bin/env python3
"""Assemble docs/reports/raised-cap-retry.json from the intermediate results in target/s3."""
import json, hashlib
S = "target/s3/"
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
def cmd(script): return [l for l in open(f"docs/reports/raised-cap-retry/{script}") if not l.startswith("#")][-5:]
passes = [
 {"name": "1a", "script": "pass1.sh", "selection": "all 4,257 capped units", "units_completed": 180, "caps": {"live_rows": 300000, "wall_seconds": 60, "private_mib": 1536}, "jobs_requested": 16, "wall_seconds": 371.51, "stopped": "SIGINT after 180 units: on course for over two hours (60 s wall caps took 73% of worker time)"},
 {"name": "1b", "script": "pass1b.sh", "selection": "units 1a did not reach", "units_completed": 87, "caps": {"live_rows": 300000, "wall_seconds": 30, "private_mib": 1200}, "jobs_requested": 15, "wall_seconds": 108.57, "stopped": "SIGINT after 87 units to lower the wall cap (30 s caps took 77% of worker time)"},
 {"name": "1c", "script": "pass1c.sh", "selection": "remaining 3,990 units", "units_completed": 3990, "caps": {"live_rows": 300000, "wall_seconds": 20, "private_mib": 1200}, "jobs_requested": 15, "wall_seconds": 2502.74, "stopped": None},
 {"name": "2", "script": "pass2.sh", "selection": "16 still-capped units with the most transitive dependents (selected after 1a/1b and the first 1c results)", "units_completed": 16, "caps": {"live_rows": 3000000, "wall_seconds": 300, "private_mib": 5500}, "jobs_requested": 2, "wall_seconds": 1569.51, "stopped": None},
 {"name": "2b", "script": "pass2b.sh", "selection": "8 still-capped units with the most sole-blocked declarations (selected when pass 2 ended)", "units_completed": 8, "caps": {"live_rows": 3000000, "wall_seconds": 240, "private_mib": 5500}, "jobs_requested": 2, "wall_seconds": 345.61, "stopped": None},
 {"name": "keep1", "script": "keep1.sh", "selection": "units of simulated batches 130 and 152 plus six typical units, certificates kept", "units_completed": 209, "caps": {"live_rows": 300000, "wall_seconds": 60, "private_mib": 1200}, "jobs_requested": 1, "wall_seconds": 28.27, "stopped": None},
 {"name": "keep2", "script": "keep2.sh", "selection": "ten largest successful units, certificates kept", "units_completed": 10, "caps": {"live_rows": 1000000, "wall_seconds": 400, "private_mib": 2600}, "jobs_requested": 10, "wall_seconds": 275.55, "stopped": None},
]
for p in passes:
    p["command"] = "".join(cmd(p["script"])).strip()
    d = {"1a": "pass1", "1b": "pass1b", "1c": "pass1c", "2": "pass2", "2b": "pass2b", "keep1": "keep1", "keep2": "keep2"}[p["name"]]
    p["units_ndjson_sha256"] = sha(S + d + "/units.ndjson")
est = lambda d: json.load(open(S + d + "/estimate.json"))
out = {
 "commit": "5ebea3f", "input_sha256": "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba",
 "timeline_utc": {"pass1a_start": "16:22:34", "reprioritised_about": "16:30", "pass1c_end": "17:12:34", "last_heavy_command_end": "17:19:08", "wait_file_removed": "17:19:12"},
 "passes": passes,
 "classification": json.load(open(S + "summary.json")),
 "wall_cap_evidence": {"pass2_and_2b_units_wall_capped_in_pass1": 20, "ok_at_240_or_300_s": 13, "ok_within_budget": 12,
                       "pass1c_successes_over_15_s": 130, "pass1c_slowest_success_s": 19.985,
                       "coverage_if_every_wall_capped_unit_fit_the_budget": {"blockers": 141, "dependency_excluded": 6207, "covered": 53631, "kind": "inferred upper bound on the syntactic graph"}},
 "estimate_before": est("estimate-before"), "estimate_after": est("estimate-after"),
 "estimate_command_after": open("docs/reports/raised-cap-retry/estimate.sh").read().strip().replace(" --chunk-rows 0", ""),
 "estimate_reproduction_note": "Add --chunk-rows 0 to the historical command when using today’s planner.",
 "graph_validation": {"syntactic_graph_dependency_excluded_old_records": 18325, "planner": 18325, "covered": [37397, 37397],
                      "after": {"graph": 49058, "planner": 49058}},
 "blockers": json.load(open(S + "blockers.json")),
 "redundancy": json.load(open(S + "redundancy.json")),
}
json.dump(out, open("docs/reports/raised-cap-retry.json", "w"), indent=1, ensure_ascii=False)
print("ok")
