# Lean 4.36 library proofs

Each Zstandard archive contains a single VLean publication. The entries in
`manifest.json` are ordered by dependency. Init starts from the empty
accumulator. Each later publication proves an extension conditional on the
previous root. Keep the unpacked files together so VLean can resolve all bases.

From the repository root, unpack the publications into a fresh directory and
check the SHA-256 digests of the **uncompressed** files.

```bash
set -euo pipefail
out=$(mktemp -d)
zstd -d --output-dir-flat="$out" lib-proofs/*.vlean.zst
python3 - "$out" <<'PY'
import hashlib, json, pathlib, sys
root = pathlib.Path(sys.argv[1])
manifest = json.loads(pathlib.Path("lib-proofs/manifest.json").read_text())
prior = manifest["empty_root"]
for item in manifest["publications"]:
    path = root / (item["library"] + ".vlean")
    if hashlib.sha256(path.read_bytes()).hexdigest() != item["sha256"]:
        raise SystemExit(f"Checksum mismatch in {path}")
    with path.open() as f:
        header = json.loads(next(f))
    if header["before"] != prior or header["after"] != item["after"]:
        raise SystemExit(f"Root mismatch in {path}")
    prior = header["after"]
    print(path, prior)
PY
```

These checks establish file integrity and root continuity. For proof verification
use `vlean open` and `vlean verify` with independently derived addresses and an
explicit axiom policy. Each manifest entry names a checked opening. The Init
opening was checked with strict publication verification against its export.
The later openings were checked against their respective initial publications.
A closed proof requires manual aggregation in manifest order. No aggregate is
included here.

The export digests identify the uncompressed Lean inputs. For packages with
multiple entry modules, the ordered module arguments belong to a single
`lake env leanexport` invocation in the pinned Mathlib environment.
