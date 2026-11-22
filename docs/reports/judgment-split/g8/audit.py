"""Cross-check the archived worker records, native outputs and manifest leaves."""
import gzip
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(name):
    path = HERE / name
    if path.suffix == ".gz":
        with gzip.open(path, "rt") as f:
            return json.load(f)
    return json.loads(path.read_bytes())


def entry(e):
    return (tuple(e["address"]), tuple(e["info"]), tuple(map(tuple, e["axioms"])))


def audit(i):
    if i == 48690:
        # The final deliverable for this target is its replayed plan.
        plan, floor = read("48690-plan.json"), read("48690-floor.json")
        recorded = read("48690-record.json")["unit"]
        costs = [x["cost"] for x in plan["singletons"]]
        assert recorded["class"] == "ok" and recorded["rule_rows"] == floor["source_rows"]
        assert recorded["rule_counts"] == read("../../init-row-census/g7/count-only-48690.json")["rule_counts"]
        assert sum(recorded["rule_counts"].values()) == floor["source_rows"]
        assert plan["export_triple"] == floor["source_export_triple"] and plan["export_core"] == recorded["export_root"]
        assert len(costs) == plan["piece_count"] and max(c["rows"] for c in costs) == plan["max_rows"] <= 150000
        assert max(c["padded_cells"] for c in costs) == plan["max_cells"]
        assert sum(c["rows"] for c in costs) == plan["rows"] and sum(c["padded_cells"] for c in costs) == plan["cells"]
        assert 1700 + (112*plan["max_cells"]+2**20-1)//2**20 == plan["modeled_upper_mib"] <= 10240
        replay = (HERE / "48690-replay.txt").read_text().splitlines()
        assert sorted(int(line.split(".bin:")[0].rsplit("/",1)[1]) for line in replay) == list(range(len(costs)))
        stopped = read("48690-stopped.json")
        assert not stopped["native_declaration_transition_verified"]
        assert sum(j["stage"]=="kernel" and j["created"] for j in stopped["workers"]) == stopped["completed_piece_proofs"]
        return dict(index=i,pieces=len(costs),imports=floor["source_imports"],native_declaration_proof=False)
    result = read(f"{i}.json")
    floor = read(f"{i}-floor.json")
    plan = read(f"{i}-plan.json")
    costs = [p["cost"] for p in plan.get("pieces", plan.get("singletons", []))]
    assert len(costs) == result["pieces"]
    for key, total, maximum in [("rows", "total_rows", "largest_rows"),
                                ("padded_cells", "total_cells", "largest_cells")]:
        assert sum(c[key] for c in costs) == result[total]
        assert max(c[key] for c in costs) == result[maximum]
    assert result["largest_rows"] <= 250000
    assert abs(result["cell_ratio"] - result["total_cells"] / result["unsplit_cells"]) < 1e-10
    assert abs(result["row_ratio"] - result["total_rows"] / result["unsplit_rows"]) < 1e-10
    assert result["modeled_lower_mib"] == max(s["modeled_floor_mib"] for s in floor["samples"])
    assert result["modeled_upper_mib"] == 1700 + (112 * result["largest_cells"] + 2**20 - 1) // 2**20
    assert result["modeled_upper_mib"] <= 10240
    for stage, summary in result["stages"].items():
        workers = [w for w in result["jobs"] if w["stage"] == stage]
        assert len(workers) == len({w["index"] for w in workers}) == summary["jobs"]
        assert all(w["created"] and w["scope_peak_bytes"] <= 10240 * 2**20 for w in workers)
        assert sum(w["scope_peak_bytes"] for w in workers) == summary["sum_of_peaks_bytes"]
        assert max(w["scope_peak_bytes"] for w in workers) == summary["peak_bytes"]
        assert sum(w["seconds"] for w in workers) == summary["sum_seconds"]
        assert max(w["seconds"] for w in workers) == summary["max_seconds"]
    assert result["stages"]["kernel"]["jobs"] == result["stages"]["link"]["jobs"] == len(costs)
    replay = (HERE / f"{i}-replay.txt").read_text().splitlines()
    assert sorted(int(line.split(".bin:")[0].rsplit("/", 1)[1]) for line in replay) == list(range(len(costs)))
    manifest = read(f"{i}-conditional-manifest.json.gz")
    [premises] = manifest["subtrees"]
    [batch] = manifest["batches"]
    [theorem] = batch
    assert premises["root"] == manifest["before_root"]
    assert manifest["before"] == [{"subtree": premises["root"]}]
    assert "after" not in manifest
    leaves = [t["entry"] for t in premises["tree"] if t != "branch"]
    assert len(leaves) == floor["source_imports"]
    assert all(e["address"] != theorem["address"] for e in leaves)
    expected = Counter(entry(e) for e in [*leaves, theorem])
    assert manifest["after_root"] == result["after"]
    source = floor["source_export_triple"]
    assert source == result["source_export_triple"]
    variants = ["conditional", "closed"] if result.get("verified_from_empty") else ["conditional"]
    for variant in variants:
        v = read(f"{i}-{variant}-verification.json.gz")
        o = read(f"{i}-{variant}-opening.json.gz")
        assert [v["address"], v["info"], o["axiom_set"]] == source
        assert [theorem["address"], theorem["info"]] == source[:2]
        assert v["conditional"] == (variant == "conditional")
        assert v["root"] == result["after"] and v["theorem_assumption_index"] is None
        if variant == "closed":
            m = read(f"{i}-closed-manifest.json.gz")
            assert m["before"] == ["empty"] and not v["assumed_triples_in_leaf_order"]
            assert v["before_root"] == m["before_root"] and m["after_root"] == result["after"]
            explicit = []
            for token in m["after"]:
                if token == "branch":
                    continue
                if "entry" in token:
                    explicit.append(token["entry"])
                else:
                    explicit.extend(m["batches"][token["batch"]])
            assert Counter(entry(e) for e in explicit) == expected
        else:
            assert v["before_root"] == manifest["before_root"]
            assert len(v["assumed_triples_in_leaf_order"]) == len(leaves)
            assert hashlib.sha256((HERE / f"{i}-conditional.proof").read_bytes()).hexdigest() == result["proof_sha256"]
    return dict(index=i, pieces=len(costs), imports=len(leaves), checked_variants=variants)


if __name__ == "__main__":
    print(json.dumps([audit(int(u)) for u in sys.argv[1:]], indent=2))
