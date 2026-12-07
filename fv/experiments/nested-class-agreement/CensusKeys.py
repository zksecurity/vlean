"""Count exported nested blocks and repeated source heads without rechecking types."""

import argparse
import collections
import json
from pathlib import Path

def scan(path):
    names = {0: ""}
    exprs = {}
    groups = {}
    nested = []
    units = 0
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "inductive" in row:
                d = row["inductive"]
                units += 1
                ts = [t["name"] for t in d["types"]]
                if not ts:
                    continue
                groups.update((t, ts[0]) for t in ts)
                count = d["types"][0].get("numNested", 0)
                if count:
                    hs = []
                    missing = []
                    for r in d["recs"]:
                        pos = sum(r[k] for k in ("numParams", "numMotives", "numMinors", "numIndices"))
                        t = r["type"]
                        for _ in range(pos):
                            expr = exprs.get(t)
                            if not expr or expr[0] != "pi":
                                break
                            t = expr[2]
                        else:
                            expr = exprs.get(t)
                            if expr and expr[0] == "pi":
                                h = exprs.get(expr[1])
                                while h and h[0] == "app":
                                    h = exprs.get(h[1])
                                if h and h[0] == "const":
                                    if h[1] not in ts:
                                        hs.append(h[1])
                                    continue
                        missing.append(names.get(r["name"], str(r["name"])))
                    counts = collections.Counter(hs)
                    group_counts = collections.Counter(groups.get(h, h) for h in hs)
                    nested.append({"root": names[ts[0]], "declared": count,
                                   "aux": [names.get(h, str(h)) for h in hs],
                                   "repeated_heads": [names[h] for h,n in counts.items() if n > 1],
                                   "repeated_groups": [names[h] for h,n in group_counts.items() if n > 1],
                                   "missing": missing})
            elif "ie" in row:
                kind = next((k for k in ("forallE", "const", "app") if k in row), None)
                if kind is not None:
                    d = row[kind]
                    if kind == "forallE":
                        exprs[row["ie"]] = ("pi", d["type"], d["body"])
                    elif kind == "const":
                        exprs[row["ie"]] = ("const", d["name"])
                    else:
                        exprs[row["ie"]] = ("app", d["fn"])
            elif "in" in row:
                n = row.get("str")
                if isinstance(n, dict):
                    pre = names[n["pre"]]
                    names[row["in"]] = (pre + "." if pre else "") + n["str"]
                else:
                    n = row["num"]
                    pre = names[n["pre"]]
                    names[row["in"]] = (pre + "." if pre else "") + str(n["i"])
    return {"path": str(path), "inductive_blocks": units, "nested": nested}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args()
    for path in args.paths:
        print(json.dumps(scan(path)), flush=True)

if __name__ == "__main__":
    main()
