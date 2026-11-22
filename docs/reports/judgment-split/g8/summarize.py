"""Summarize completed cut/proof workers and their native publication statement."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
index, run = int(sys.argv[1]), Path(sys.argv[2]).resolve()
plan = json.loads((run/"plan.json").read_bytes())
result = json.loads((run.parent/(run.name+"-cut.json")).read_bytes())
jobs = [json.loads(l) for l in (run.parent/(run.name+".log")).read_text().splitlines() if l.startswith('{"')]
assert all(j["created"] for j in jobs if j["stage"] in ("kernel", "link", "join"))
with gzip.open(ROOT/"docs/reports/init-row-census/g7/units.ndjson.gz", "rt") as f:
    g7 = next(r for r in map(json.loads, f) if r["index"] == index)
rows = g7["rule_rows"] or 6656030
layout = json.loads((HERE/f"{index}-size.json").read_bytes())
cells = layout["padded_cells"]
assert g7["padded_cells"] is None or g7["padded_cells"] == cells
pieces = list(plan["pieces"].values())
exports = [tuple(y["judgment"]["payload"][0]) for p in pieces for y in p["exports"] if "judgment" in y]
peak_cells = max(p["cost"]["padded_cells"] for p in pieces)
summary = dict(index=index, unsplit_rows=rows, unsplit_cells=cells, unsplit_cells_estimated=False,
    pieces=len(pieces), total_rows=sum(p["cost"]["rows"] for p in pieces),
    total_cells=sum(p["cost"]["padded_cells"] for p in pieces),
    largest_rows=max(p["cost"]["rows"] for p in pieces), largest_cells=peak_cells,
    judgment_exports=len(exports), distinct_judgment_addresses=len(set(exports)),
    largest_judgment_interface=max(sum("judgment" in x for x in p["imports"]+p["exports"]) for p in pieces),
    largest_interface=max(len(p["imports"])+len(p["exports"]) for p in pieces),
    cut_seconds=result["cut_seconds"], worker_budget_mib=plan["budget"]["memory_mib"],
    modeled_upper_mib=1700+(peak_cells*112+2**20-1)//2**20,
    proof_sha256=hashlib.sha256((run/"final.proof").read_bytes()).hexdigest(),
    before=plan["manifest"]["before_root"], after=plan["manifest"]["after_root"],
    declaration=plan["manifest"]["batches"][0][0], export_core=result["export_core"],
    jobs=jobs)
summary["row_ratio"]=summary["total_rows"]/rows
summary["cell_ratio"]=summary["total_cells"]/cells
summary["stages"]={}
for stage in ["kernel","link","join"]:
    group=[j for j in jobs if j["stage"]==stage]
    assert len(group) == (len(pieces) if stage != "join" else sum(n["layer"]>0 for n in plan["nodes"]))
    summary["stages"][stage]=dict(jobs=len(group),max_seconds=max(j["seconds"] for j in group),
        sum_seconds=sum(j["seconds"] for j in group),peak_bytes=max(j["scope_peak_bytes"] for j in group),
        sum_of_peaks_bytes=sum(j["scope_peak_bytes"] for j in group))
(HERE/f"{index}.json").write_text(json.dumps(summary,indent=2)+"\n")
