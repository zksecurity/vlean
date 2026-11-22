"""Check the exact accepted bins in a completed bounded survey and tabulate them."""
import gzip
import json
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRATCH = HERE.parents[3] / "target/g8/survey"
GROUP = re.compile(r"^group (\d+): (\d+) rows, (\d+) cells, (\d+) imports, (\d+) exports$")
ACCEPT = re.compile(r"^accepted piece (\d+): (\d+) rows, (\d+) cells, ")


def main():
    survey = json.loads((HERE / "survey.json").read_bytes())
    rows = ["# Ordinary-worker plan-only survey", "",
            "The population is ordered by recorded rule rows, with padded cells breaking ties. "
            "Every accepted piece passed reference replay and K trace sizing with a hard 150,000-row and 10,240 MiB limit. "
            "The search allowed 300 seconds per unit and 2,700 seconds overall. The search produced no proofs.", "",
            "| Unit | Whole rows | Whole cells | Result | Pieces | Max rows | Max cells | Modeled K MiB | Largest interface | Wall s |",
            "|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|"]
    evidence = []
    for r in survey:
        i = r["index"]
        status = r["status"]
        detail = dict(index=i, status=status)
        log = SCRATCH / f"{i}.log"
        resumed = SCRATCH.with_name("survey-resumed") / log.name
        if resumed.is_file():
            log = resumed
        if log.is_file():
            text = log.read_text()
            detail["log"] = text
        if status == "plan found":
            pieces = []
            current = None
            for line in text.splitlines():
                if m := GROUP.match(line):
                    current = tuple(map(int,m.groups()))
                elif m := ACCEPT.match(line):
                    assert current[:3] == tuple(map(int,m.groups())) and current[0] == len(pieces)
                    _, n, c, imports, exports = current
                    pieces.append(dict(rows=n, cells=c, imports=imports, exports=exports))
            assert len(pieces) == r["pieces"]
            assert max(p["rows"] for p in pieces) == r["largest_rows"] <= 150000
            assert max(p["cells"] for p in pieces) == r["largest_cells"]
            assert 1700 + (112*r["largest_cells"]+2**20-1)//2**20 == r["modeled_upper_mib"] <= 10240
            r["largest_interface"] = max(p["imports"]+p["exports"] for p in pieces)
            r["total_piece_rows"] = sum(p["rows"] for p in pieces)
            r["total_piece_cells"] = sum(p["cells"] for p in pieces)
        elif status == "not attempted":
            r["reason"] = "45-minute survey limit"
        elif status == "no plan found":
            if r.get("reason") == "deadline":
                r["reason"] = "45-minute survey limit" if r is survey[-1] or r["seconds"] < 298 else "5-minute unit limit"
            elif "Error: " in text:
                r["reason"] = text.split("Error: ")[-1].splitlines()[0]
        label = status if status=="plan found" else status + " (" + r.get("reason","unavailable") + ")"
        cols = [str(i), f"{r['rows']:,}", f"{r['cells']:,}", label]
        for k in ("pieces","largest_rows","largest_cells","modeled_upper_mib","largest_interface"):
            cols.append(f"{r[k]:,}" if k in r else "—")
        cols.append(f"{r['seconds']:.2f}" if "seconds" in r else "—")
        rows.append("| " + " | ".join(cols) + " |")
        evidence.append(detail)
    (HERE/"survey.json").write_text(json.dumps(survey,indent=2)+"\n")
    (HERE/"survey.md").write_text("\n".join(rows)+"\n")
    data="".join(json.dumps(x,separators=(",",":"))+"\n" for x in evidence)
    (HERE/"survey-logs.ndjson.gz").write_bytes(gzip.compress(data.encode(),mtime=0))
    print(dict(Counter(r["status"] for r in survey)))


if __name__ == "__main__":
    main()
