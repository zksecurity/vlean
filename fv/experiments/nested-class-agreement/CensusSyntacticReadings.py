"""Measure literal former counts and the raw recursive flag on nested exports."""

import argparse
import json
from pathlib import Path


def scan(path):
    names = {0: ""}
    expressions = {}
    nested = 0
    failed = 0
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                suffix = part.get("str", str(part.get("i")))
                before = names[part["pre"]]
                names[row["in"]] = before + ("." if before else "") + suffix
            elif "ie" in row:
                if "const" in row:
                    node = ("const", (), row["const"]["name"])
                elif "proj" in row:
                    d = row["proj"]
                    node = ("proj", (d["struct"],), d["typeName"])
                else:
                    kind = next(k for k in row if k != "ie")
                    d = row[kind]
                    if kind in ("forallE", "lam"):
                        children = (d["type"], d["body"])
                    elif kind == "app":
                        children = (d["fn"], d["arg"])
                    elif kind == "letE":
                        children = (d["type"], d["value"], d["body"])
                    elif kind in ("sort", "bvar", "lit", "natVal", "strVal"):
                        children = ()
                    else:
                        raise ValueError(f"unsupported expression {kind} in {path}")
                    node = (kind, children, None)
                expressions[row["ie"]] = node
            elif "inductive" in row:
                d = row["inductive"]
                if not any(t.get("numNested", 0) for t in d["types"]):
                    continue
                nested += 1
                slots = {t["name"] for t in d["types"]}
                nparams = d["types"][0]["numParams"]
                bad_counts = []
                for t in d["types"]:
                    e = t["type"]
                    binders = 0
                    while expressions[e][0] == "forallE":
                        binders += 1
                        e = expressions[e][1][1]
                    if expressions[e][0] != "sort" or binders != nparams + t["numIndices"]:
                        bad_counts.append(names[t["name"]])

                def mentions(start):
                    pending, seen = [start], set()
                    while pending:
                        e = pending.pop()
                        if e in seen:
                            continue
                        seen.add(e)
                        kind, children, owner = expressions[e]
                        if kind in ("const", "proj") and owner in slots:
                            return True
                        pending.extend(children)
                    return False

                recursive = False
                for ctor in d["ctors"]:
                    e = ctor["type"]
                    while expressions[e][0] == "forallE":
                        domain, e = expressions[e][1]
                        recursive = recursive or mentions(domain)
                bad_flags = [names[t["name"]] for t in d["types"] if t["isRec"] != recursive]
                failed += bool(bad_counts or bad_flags)
                print(json.dumps({"file": str(path), "root": names[d["types"][0]["name"]],
                                  "bad_counts": bad_counts, "bad_flags": bad_flags}), flush=True)
    return nested, failed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args()
    counts = [scan(path) for path in args.paths]
    print(json.dumps({"files": len(counts), "nested": sum(n for n, _ in counts),
                      "failed": sum(n for _, n in counts)}), flush=True)


if __name__ == "__main__":
    main()
