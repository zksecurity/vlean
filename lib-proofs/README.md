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

## Mathlib prefix publications

The numbered Mathlib files form a single chain after ImportGraph. Each file
extends its predecessor. Keep all earlier files when checking a later one.
The last entry's `cumulative_mathlib_units` gives the coverage of the chain.
The full export contains 549,633 Mathlib admission units. Each inductive
block counts once. An input prefix may include units deferred to a later
publication.

For these files the export is a prefix of the pinned `Mathlib` module export.
Count top-level admission records (`inductive`, `thm`, `def`, `opaque`, `quot`,
`axiom`) from one, keeping every intervening line. Include the line at
`through_export_unit`, including its newline. The export digest covers those
exact bytes. The full export has SHA-256
`e1b400ff20d16bd0146455dc09a1c984e4c6de7b9507e2a500fcca5f80e4fdfd`.

For Mathlib-01, the finishing prover used the source corresponding to the
listed commit and resumed checked work from earlier builds. The prover digest
identifies the executable bound to the final run. Each checked opening is
conditional on the preceding publication.

### Mathlib-04 coverage

Mathlib-04 includes all 1,386 batches planned when recording stopped. We
reconstructed the plan from the recorded witnesses and checked every batch
ID against the saved schedule before finishing the proofs. The input ends
at export unit 156,235. The 22 names in `deferred_mathlib_units` were
unplanned and remain outside the proof. A later run can include them by
using the cumulative export with Mathlib-04 as its initial publication.
The chain covers 127,854 Mathlib admission units through this step.

Mathlib-04 resumed work saved before a witness generation fix. The finishing
prover reused checked batches from the build in `resumed_from`. Both builds
use the same verification key. The additional opening for
`FirstOrder.Language.orderLHom_onRelation` checks the declaration that
stopped the first attempt against the Mathlib-03 root.
