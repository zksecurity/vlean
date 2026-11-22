"""Discharge the import tree of one split proof using the retained G4 publication."""
import gzip
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BIN = ROOT / "target/g8/build/release/vlean-plan"
INIT = ROOT / "target/c3-native-init.ndjson"
G4 = HERE.parent
UNIT, RUN = int(sys.argv[1]), Path(sys.argv[2]).resolve()
OUT = RUN.parent / f"{UNIT}-closure"
OUT.mkdir(exist_ok=True)
os.environ["RAYON_NUM_THREADS"] = "8"


def execute(folder, label, args):
    with (folder / f"{label}.log").open("w") as f:
        subprocess.run(["systemd-run", "--scope", "-q", "-p", "MemoryMax=10240M", "-p",
                        "MemorySwapMax=0", *args], stdout=f, stderr=subprocess.STDOUT, check=True)


def canonical(items):
    if len(items) == 1:
        return items[0]
    split = 1 << ((len(items) - 1).bit_length() - 1)
    return (canonical(items[:split]), canonical(items[split:]))


with gzip.open(G4 / "publication-26605-13263.json.gz", "rt") as f:
    base = (ROOT / json.load(f)["plan"]["log"]).parent / "proof"
missing = set(json.loads((HERE / "closure.json").read_bytes())[str(UNIT)]["missing_units"])
coverage = OUT / "coverage.ndjson"
names = []
with gzip.open(ROOT / "docs/reports/init-row-census/g7/units.ndjson.gz", "rt") as f, coverage.open("w") as out:
    with gzip.open(ROOT / "docs/reports/certificate-reuse/init-units.ndjson.gz", "rt") as old:
        for line, prev in zip(f, old, strict=True):
            x, y = json.loads(line), json.loads(prev)
            assert x["index"] == y["index"]
            if x["index"] in missing:
                print(json.dumps(dict(index=x["index"], name=x["name"], members=y["members"], rule_rows=x["rule_rows"],
                                      store_rows=x["store_rows"], **{"class": "ok"})), file=out)
                names.extend(["--name", x["name"]])
ext = OUT / "extension"
execute(OUT, "plan", [BIN, "plan", INIT, ext, "--coverage", coverage, "--strict",
                      "--base", base/"manifest.json", *names])
execute(OUT, "run", [BIN, "run", INIT, ext])
execute(OUT, "extend", [BIN, "replace", OUT/"extended", base, ext, ""])
# Composed E-root manifests use explicit postorder after items and canonical batches.
m = json.loads((OUT/"extended/manifest.json").read_bytes())
stack = []
for token in m["after"]:
    if token == "branch":
        right = stack.pop()
        stack.append((stack.pop(), right))
    elif "batch" in token:
        stack.append(canonical(m["batches"][token["batch"]]))
    else:
        stack.append(token["entry"])
assert len(stack) == 1
paths = {}
def descend(tree, path):
    if isinstance(tree, tuple):
        descend(tree[0], path+"L")
        descend(tree[1], path+"R")
    else:
        paths[tuple(tree["address"])] = path
descend(stack[0], "")
conditional = json.loads((RUN/"manifest.json").read_bytes())
[subtree] = conditional["subtrees"]
tokens = ["branch" if token == "branch" else paths[tuple(token["entry"]["address"])] for token in subtree["tree"]]
execute(OUT, "prune", [BIN, "rearrange", OUT/"imports", OUT/"extended", *tokens])
assert json.loads((OUT/"imports/manifest.json").read_bytes())["after_root"] == conditional["before_root"]
execute(OUT, "compose", [BIN, "replace", OUT/"closed", OUT/"imports", RUN, ""])
