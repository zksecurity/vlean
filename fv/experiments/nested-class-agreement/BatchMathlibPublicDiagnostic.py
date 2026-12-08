"""Measure inventoried Mathlib nested blocks using existing Lean environments.

Each block has a separate 14-minute limit and log. Results are diagnostic
projections over dependencies loaded as data, not full certificate witnesses.
The JSON is rewritten after each block so an interrupted run can be resumed.
"""

import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path


def parse_log(text):
    verdict = re.search(r"^## .*: con-leche (ACCEPT|REJECT.*)$", text, re.M)
    typing = re.search(r"^  typing:(.*)$", text, re.M)
    generator = re.search(r"pubGen types equal: (\d+)/(\d+); literal-vs-walked datum diffs: (\d+)", text)
    rows = re.search(r"same-ctor \(row,class\) pairs: (\d+); literal match (\d+); con-leche match needing defeq (\d+); con-leche apart (\d+) \(of which unary fvar-vs-C\(fvar\) shape (\d+)\)", text)
    selection = re.search(r"selection certificate (true|false); agrees with actual (true|false)", text)
    key_pairs = re.search(r"certified key pairs: (\d+); match (\d+); apart (\d+); missing (\d+)", text)
    term = re.search(r"finite term certificate (\d+)/(\d+)", text)
    walked = re.search(r"walked generator: types (\d+)/(\d+); rules (\d+)/(\d+); generated types typed (\d+)/(\d+)", text)
    row_cert = re.search(r"row certificate (\d+)/(\d+); constructors with own rows (\d+)/(\d+)", text)
    leaves = re.search(r"checker-leaf certificate infer (\d+)/(\d+); normal (\d+)/(\d+); sort (\d+)/(\d+)", text)
    sites = re.search(r"literal root sites (\d+)/(\d+)", text)
    return {
        "checker": verdict.group(1) if verdict else None,
        "typing": {name: {"pass": int(passed), "total": int(total)}
                   for name, passed, total in re.findall(r"([\w+-]+) (\d+)/(\d+)", typing.group(1) if typing else "")},
        "generator": dict(zip(("equal", "total", "walked_differences"), map(int, generator.groups()))) if generator else None,
        "rows": dict(zip(("pairs", "literal_match", "conversion_match", "apart", "unary_shape"), map(int, rows.groups()))) if rows else None,
        "selection": {"certified": selection.group(1) == "true", "agrees": selection.group(2) == "true",
                      **dict(zip(("pairs", "match", "apart", "missing"), map(int, key_pairs.groups())))} if selection and key_pairs else None,
        "terms": dict(zip(("typed", "total"), map(int, term.groups()))) if term else None,
        "walked": dict(zip(("types_equal", "types", "rules_equal", "rules", "types_typed", "types_total"), map(int, walked.groups()))) if walked else None,
        "row_cert": dict(zip(("certified", "total", "own", "ctors"), map(int, row_cert.groups()))) if row_cert else None,
        "leaves": dict(zip(("infer_ok", "infer", "normal_ok", "normal", "sort_ok", "sort"), map(int, leaves.groups()))) if leaves else None,
        "sites": dict(zip(("literal", "total"), map(int, sites.groups()))) if sites else None,
        "diagnostic_complete": bool((verdict and typing and generator and rows) or (selection and key_pairs) or (term and walked) or sites or leaves or row_cert),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--inventory", type=Path, default=Path(__file__).with_name("MathlibNestedInventory.json"))
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--phase", choices=("baseline", "selection", "terms", "extended", "sites", "leaves", "rows"), default="baseline")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    result_path = args.output / "results.json"
    saved = json.loads(result_path.read_text()) if args.resume and result_path.exists() else {"kind": "diagnostic projections, not certificate witnesses", "blocks": []}
    by_name = {item["root"]: item for item in saved["blocks"]}
    inventory = json.loads(args.inventory.read_text())["blocks"]
    if args.limit is not None:
        inventory = inventory[:args.limit]
    runner = Path(__file__).with_name("RunMathlibPublicDiagnostic.py")
    for block in inventory:
        root = block["names"][0]
        if root in by_name and by_name[root].get("exit") == 0 and by_name[root].get("diagnostic_complete"):
            print(f"reuse {root}", flush=True)
            continue
        log = args.output / f"{block['ordinal']:02d}.log"
        started = time.monotonic()
        process = subprocess.run([sys.executable, str(runner), root, str(log), "--phase", args.phase],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=870)
        text = log.read_text() if log.exists() else ""
        item = {"root": root, "members": block["names"], "exit": process.returncode,
                "seconds": round(time.monotonic() - started, 2), "log": log.name,
                "runner_output": process.stdout.strip(), **parse_log(text)}
        by_name[root] = item
        saved["blocks"] = list(by_name.values())
        result_path.write_text(json.dumps(saved, indent=2) + "\n")
        print(f"{len(saved['blocks'])}/{len(inventory)} {root}: exit={item['exit']} checker={item['checker']} seconds={item['seconds']}", flush=True)


if __name__ == "__main__":
    main()
