"""Read literal original and auxiliary major domains from nested exports."""

import argparse
import json
from pathlib import Path


def scan(path):
    names = {0: ""}
    components, levels, expressions = {}, {}, {}
    count = failed = 0
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                kind = "str" if "str" in row else "num"
                value = part["str"] if kind == "str" else part["i"]
                components[row["in"]] = (part["pre"], kind, value)
                before = names[part["pre"]]
                names[row["in"]] = before + ("." if before else "") + str(value)
            elif "il" in row:
                levels[row["il"]] = ("param", row["param"]) if "param" in row else ("other", None)
            elif "ie" in row:
                kind = next(k for k in row if k != "ie")
                expressions[row["ie"]] = (kind, row[kind])
            elif "inductive" in row:
                d = row["inductive"]
                if not any(t.get("numNested", 0) for t in d["types"]):
                    continue
                count += 1
                member_names = {m["name"] for m in d["types"]}
                prefix = d["types"][0]["numParams"] + len(d["recs"]) + sum(len(r["rules"]) for r in d["recs"])
                originals, auxiliary = [], []

                def major(rec):
                    e = rec["type"]
                    position = prefix + rec["numIndices"]
                    for _ in range(position):
                        kind, data = expressions[e]
                        if kind != "forallE":
                            return None
                        e = data["body"]
                    kind, data = expressions[e]
                    if kind != "forallE":
                        return None
                    e, args = data["type"], []
                    while expressions[e][0] == "app":
                        data = expressions[e][1]
                        args.append(data["arg"])
                        e = data["fn"]
                    kind, data = expressions[e]
                    return (data, args[::-1], position) if kind == "const" else None

                original_ids = set()
                for m in d["types"]:
                    candidates = [r for r in d["recs"] if components.get(r["name"]) == (m["name"], "str", "rec")]
                    if len(candidates) != 1:
                        originals.append(names[m["name"]])
                        continue
                    rec = candidates[0]
                    original_ids.add(rec["name"])
                    reading = major(rec)
                    large = len(rec["levelParams"]) - len(m["levelParams"])
                    if reading is None or large not in (0, 1):
                        originals.append(names[m["name"]])
                        continue
                    head, args, position = reading
                    actual_levels = [levels[u] for u in head["us"]]
                    expected_levels = [("param", u) for u in rec["levelParams"][large:]]
                    actual_params = [expressions[a] for a in args[:d["types"][0]["numParams"]]]
                    expected_params = [("bvar", position - 1 - j) for j in range(d["types"][0]["numParams"])]
                    if head["name"] != m["name"] or actual_levels != expected_levels or actual_params != expected_params:
                        originals.append(names[m["name"]])
                for rec in d["recs"]:
                    if rec["name"] in original_ids:
                        continue
                    reading = major(rec)
                    if reading is None or reading[0]["name"] in member_names:
                        auxiliary.append(names[rec["name"]])
                failed += bool(originals or auxiliary)
                print(json.dumps({"file": str(path), "root": names[d["types"][0]["name"]],
                                  "bad_original": originals, "bad_auxiliary": auxiliary}), flush=True)
    return count, failed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args()
    results = [scan(path) for path in args.paths]
    print(json.dumps({"files": len(results), "nested": sum(n for n, _ in results),
                      "failed": sum(n for _, n in results)}), flush=True)


if __name__ == "__main__":
    main()
