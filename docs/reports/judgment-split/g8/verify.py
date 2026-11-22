"""Verify one target opening with the native consumer and the exported names."""
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPORT = ROOT / "target/c3-native-init.ndjson"
BIN = ROOT / "target/g8/build/release/vlean-plan"
index, run, variant = int(sys.argv[1]), Path(sys.argv[2]).resolve(), sys.argv[3]
with EXPORT.open("rb") as src:
    assert hashlib.file_digest(src, "sha256").hexdigest() == "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba"
m = json.loads((run / "manifest.json").read_bytes())
with gzip.open(ROOT / "docs/reports/init-row-census/g7/units.ndjson.gz", "rt") as f:
    target = next(u["name"] for u in map(json.loads, f) if u["index"] == index)
b, j, entry = next((b, j, e) for b, batch in enumerate(m["batches"])
                   for j, e in enumerate(batch) if e["name"] == target)
addresses = {}
for file in HERE.parent.glob("manifest-*.json.gz"):
    with gzip.open(file, "rt") as f:
        addresses.update((tuple(e["address"]), e["name"]) for batch in json.load(f)["batches"] for e in batch)
before = [] if variant == "closed" else m["subtrees"][0]["tree"]
leaves = [q["entry"] for q in before if isinstance(q, dict)]
addresses.update((tuple(e["address"]), e["name"]) for e in leaves)
wanted = {target, *(e["name"] for e in leaves)}
wanted.update(addresses[tuple(d)] for e in [*leaves,entry] for d in e["axioms"])
names = {0: ("", [])}
components = {}
with EXPORT.open() as f:
    for line in f:
        if '"in"' not in line:
            continue
        row = json.loads(line)
        if "in" not in row:
            continue
        node = row.get("str") or row["num"]
        prefix, path = names[node["pre"]]
        key = "str" if "str" in node else "num"
        value = str(node.get("str", node.get("i")))
        spelling = (prefix + "." if prefix else "") + value
        child = path + [{key: value}]
        names[row["in"]] = spelling, child
        if spelling in wanted:
            components[spelling] = child
allowed = lambda e: [components[addresses[tuple(a)]] for a in e["axioms"]]
policy = dict(root=m["after_root"], theorem=components[target], allowed_axioms=allowed(entry),
              before=["branch" if q == "branch" else {"entry":dict(declaration=components[q["entry"]["name"]],
                       axioms=allowed(q["entry"]))} for q in before])
(run/"policy.json").write_text(json.dumps(policy))
with (run/"opening.json").open("w") as f:
    subprocess.run([BIN, "opening", run/"manifest.json", str(b), str(j)], stdout=f, check=True)
flags = ["--strict-publication",run/"manifest.json"] if variant == "closed" else ["--allow-conditional"]
result = json.loads(subprocess.check_output(["systemd-run", "--scope", "-q", "-p","MemoryMax=10G","-p","MemorySwapMax=0",
    ROOT/"target/release/vlean-verify",*flags,EXPORT,run/"policy.json",run/"opening.json",run/"final.proof"]))
assert result["conditional"] == (variant != "closed")
assert result["before_root"] == m["before_root"] and result["root"] == m["after_root"]
assert result["theorem_assumption_index"] is None
# Preserve the native verifier inputs as well as its result. The large export
# is the pinned G7 input; hashing it once identifies it in both publications.
stem = HERE / f"{index}-{variant}"
shutil.copyfile(run/"final.proof", stem.with_suffix(".proof"))
for filename in ("manifest", "opening", "policy"):
    data = (run/f"{filename}.json").read_bytes()
    (HERE/f"{stem.name}-{filename}.json.gz").write_bytes(gzip.compress(data,mtime=0))
with gzip.open(HERE/f"{index}-{variant}-verification.json.gz","wt") as f:
    json.dump(result,f,separators=(",",":"))
print(json.dumps(dict(index=index, publication=variant, conditional=result["conditional"], before=m["before_root"],
    after=m["after_root"], assumed=len(result["assumed_triples_in_leaf_order"]),
    proof_sha256=hashlib.sha256((run/"final.proof").read_bytes()).hexdigest())))
