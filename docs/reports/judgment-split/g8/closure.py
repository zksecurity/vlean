"""Estimate additional dependency work using G7 inputs and the G4 packing model."""
import gzip
import json
import math
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
model = runpy.run_path(str(ROOT / "scripts/judgment-split-demo.py"))
old, syntactic = model["graph_inputs"]()
with gzip.open(ROOT / "docs/reports/init-row-census/g7/units.ndjson.gz", "rt") as f:
    census = {r["index"]: r for r in map(json.loads, f)}
graph = {i: set(r["dependencies"]) | set(syntactic[i]) for i, r in census.items()}
record_file = HERE / "48690-record.json"
if record_file.exists():
    graph[48690].update(json.loads(record_file.read_bytes())["unit"]["replayed_dependencies"])
retained = {}
for manifest in HERE.parent.glob("manifest-*.json.gz"):
    with gzip.open(manifest, "rt") as f:
        retained[manifest.name] = {e["name"] for b in json.load(f)["batches"] for e in b}
capacity = 79953920
results = {}
for target in [4411, 48690]:
    ancestors = set(model["closure"](graph, target)) - {target}
    work = {}
    over = []
    for i in ancestors:
        r = census[i]
        rows, cells, terms = r["rule_rows"], r["padded_cells"], r["store_rows"]["expressions"]
        n = max(math.ceil(rows/250000), math.ceil(cells/capacity))
        if n > 1:
            over.append(i)
        # Optimistic forecast for oversized dependencies assumes zero duplication.
        work[i] = {"native": {"pieces": [
            dict(cost=dict(rows=(rows+k)//n, padded_cells=(cells+k)//n),
                 terms=(terms+k)//n, declaration_imports=len(graph[i])) for k in range(n)]}}
    def forecast(population):
        groups = model["packing"](population, graph, old, work, 83, 106)
        return model["estimate_cost"](groups, 18.6)
    base = "manifest-26605-13263.json.gz"
    missing = sorted(i for i in ancestors if not set(old[i]["members"]).issubset(retained[base]))
    results[target] = dict(units=len(ancestors), oversized=sorted(over),
                           from_empty=forecast(ancestors), base=base,
                           missing_units=missing, extension=forecast(missing))
print(json.dumps(results, indent=2))
