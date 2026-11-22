"""Model serial recording and ordinary split workers using the saved Init census."""
import gzip
import json
import math
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
G7 = HERE.parents[1] / "init-row-census/g7"
MIB = 2**20
GIB = 2**30


def read(name):
    return json.loads((HERE / name).read_bytes())


def k_mib(cells):
    return 1700 + (112*cells + MIB-1)//MIB


def largest(rows, field):
    row = max(rows, key=lambda x: x[field])
    return {k: row[k] for k in ("index", "name", "kind", "rule_rows", "padded_cells", "estimated_k_mib")}


def main():
    with gzip.open(G7 / "units.ndjson.gz", "rt") as f:
        units = list(map(json.loads, f))
    recording = read("48690-record.json")
    surrogate = next(u for u in units if u["index"] == 48690)
    surrogate.update(rule_rows=recording["unit"]["rule_rows"], padded_cells=read("48690-size.json")["padded_cells"])
    surrogate["estimated_k_mib"] = k_mib(surrogate["padded_cells"])
    assert all(u["recorder_class"] == "ok" or u["index"] == 48690 for u in units)
    assert all(k_mib(u["padded_cells"]) == u["estimated_k_mib"] for u in units)
    ordinary = {u["index"] for u in units if u["rule_rows"] > 250000 or u["estimated_k_mib"] > 10240}
    assert len(ordinary) == 96 and all(u["kind"] == "theorem" for u in units if u["index"] in ordinary)
    survey = read("survey.json")
    assert {r["index"] for r in survey} == ordinary - {4411,48690}
    cuts = {r["index"]: r["pieces"] for r in survey if r["status"] == "plan found"}
    array = read("4411.json")
    utf8 = read("48690-plan.json")
    cuts.update({4411:array["pieces"],48690:utf8["piece_count"]})
    work = {r["index"]:(r["total_piece_rows"],r["total_piece_cells"]) for r in survey if "total_piece_rows" in r}
    work.update({4411:(array["total_rows"],array["total_cells"]),48690:(utf8["rows"],utf8["cells"])})
    # Rough scenarios use the two large targets' observed duplication and
    # occupancy. These are extrapolations, not upper or lower guarantees.
    fits = [(array["row_ratio"],array["cell_ratio"],array["total_rows"]/array["pieces"]),
            (utf8["rows"]/surrogate["rule_rows"],utf8["cells"]/surrogate["padded_cells"],utf8["rows"]/utf8["piece_count"])]
    hosts = []
    for gb in (16,30,32,64):
        available_gib = gb*10**9/GIB - 4
        large_gib = math.floor(available_gib)
        width = large_gib*1024
        needs = [u for u in units if u["rule_rows"] > 250000 or u["estimated_k_mib"] > width]
        measured = [cuts[u["index"]] for u in needs if u["index"] in cuts]
        unknown = [u for u in needs if u["index"] not in cuts]
        projected = [sum(max(2,math.ceil(u["rule_rows"]*ratio/occupancy)) for u in unknown)
                     for ratio,_,occupancy in fits]
        source_rows = sum(u["rule_rows"] for u in needs)
        source_cells = sum(u["padded_cells"] for u in needs)
        work_unknown = [u for u in needs if u["index"] not in work]
        observed_rows = sum(work[u["index"]][0] for u in needs if u["index"] in work)
        observed_cells = sum(work[u["index"]][1] for u in needs if u["index"] in work)
        row_projection = sorted((observed_rows + sum(u["rule_rows"]*rf for u in work_unknown))/source_rows for rf,_,_ in fits)
        cell_projection = sorted((observed_cells + sum(u["padded_cells"]*cf for u in work_unknown))/source_cells for _,cf,_ in fits)
        hosts.append(dict(nominal_gb=gb, modeled_single_k_gib=large_gib,
            memory_only_whole=sum(u["estimated_k_mib"]<=width for u in units),
            whole=len(units)-len(needs),need_cut=len(needs),found_cut_units=len(measured),
            missing_cut_units=len(unknown),found_pieces=sum(measured),
            projected_split_pieces=[sum(measured)+min(projected),sum(measured)+max(projected)],
            splitting_row_ratio_scenarios=row_projection, splitting_cell_ratio_scenarios=cell_projection,
            ordinary_10gib_proof_slots=math.floor(available_gib/10),
            full_recorder_fits=recording["scope_peak_bytes_including_loader"] <= available_gib*GIB))
    blocks = [u for u in units if u["kind"] == "inductive-block"]
    data=dict(admission_units=len(units),declaration_names=sum(len(u["members"]) if isinstance(u["members"],list) else u["members"] for u in units),
        g7_replayed=len(units)-1,ordinary_over_g7=len(ordinary-{48690}),ordinary_over_with_surrogate=len(ordinary),
        survey_population=len(survey),survey_status=Counter(r["status"] for r in survey),
        cuttable_kind_counts=Counter(u["kind"] for u in units if u["index"] in ordinary),
        inductive_blocks=len(blocks),largest_block_by_memory=largest(blocks,"estimated_k_mib"),
        largest_block_by_rows=largest(blocks,"rule_rows"),kinds={k:largest([u for u in units if u["kind"]==k],"estimated_k_mib")
            for k in sorted({u["kind"] for u in units})},
        ordinary_whole_strict_150k=sum(u["rule_rows"]<=150000 and u["estimated_k_mib"]<=10240 for u in units),
        row_only_over_250k=sum(u["rule_rows"]>250000 for u in units),
        ordinary_max_single_k_mib=max([read("4411.json")["modeled_upper_mib"],read("48690-plan.json")["modeled_upper_mib"]]+
                                      [r["modeled_upper_mib"] for r in survey if r["status"]=="plan found"]),
        extra_whole_at_larger_budget=[u["index"] for u in units if u["index"] in ordinary and u["rule_rows"]<=250000],
        recording_scope_peak_bytes=recording["scope_peak_bytes_including_loader"],
        reserve_gib=4,hosts=hosts)
    (HERE/"machines.json").write_text(json.dumps(data,indent=2)+"\n")


if __name__ == "__main__":
    main()
