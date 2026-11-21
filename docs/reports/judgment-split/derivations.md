# Deriving the focused records

The retained scratch root is `target/g-run/g4`. The unit records give paths
relative to the checkout for each recorder, cut, plan, worker pipeline and
verification log. The first three-target invocation used the stride search.
Its two 360 s outcomes are preserved in `initial-cut-deadlines.json`. The
original recorder's `targets/scan/summary.json` is `target-recording.json`.
The second native screen reused these certificates and the paired proof run
resumed its completed plan. The successful unit records come from both
invocations. The first driver printed a null publication-status field for
22756. Its archived status was filled from the successful strict verifier log.

| Record | Inputs and calculation |
|---|---|
| `proof-topology.json` | From each durable `proof/plan.json`, enumerate the nodes in order and retain their batch, layer and child indices. A Link leaf reaches one physical batch. A parent reaches the union of its children. |
| `proof-summary.json` | `python3 scripts/judgment-proof-summary.py` checks both proof hashes and reproduces the full summary from the saved topology, unit and publication records. A target owns the physical batches for its unit and the Join workers within its Rearrange subtree. The other workers compose the root or establish prerequisites. |
| `hard-cut-costs.json` | Each corresponding `unit-*.json` carries the measured whole and individual piece costs under `native`. Sum each cost column across pieces and retain the source store sizes, costing scope and native glue time. |
| `small-table-padding.json` | Use `target/release/examples/judgment_cut CERT cost` on the original recorded unit and `target/release/examples/judgment_cut PLAN piece-costs` on both durable plans. Extract small-table allocation and inactive-selector cells for the whole and each target piece, then sum pieces within their own unit. |
| `26605-cut-comparison.json` | The first deadline is in `initial-cut-deadlines.json`. The instrumented stride, unique-consumer and inclusive-size trials are `26605-profile.log`, `26605-shortlist.log` and `26605-cones.log`. The final pair score is measured on the same certificate in the 26605 native record. |
| `id-proof.json` | A 12-row PhaseA invocation of the original small driver selected idProof. Its run, verifier and proof digest are archived. The four-row useAxiom fixture subsequently became the default small demonstration. |
| `count.json`, `evidence-index.ndjson.gz` | Run `python3 scripts/judgment-split-demo.py --count-strict --check` from an ordinary checkout. Byte comparison uses the recorded Python version and requires no proof scratch or binaries. The command without `--check` regenerates both files. |
| `importer-interfaces.json.gz`, `interface-audit.json` | `--measure-interfaces` uses the existing `replay --index` and `vlean-import --axioms` metadata commands on the pinned export, then joins name, address and core for every interface in the native sample and prefix. Run `python3 scripts/test-judgment-split-count.py` for the in-memory negative tests. |
| `verified-again.json`, `early-fits-checked.json` | `--audit-publications` runs all three target openings against the saved proof bytes. `--audit-early-fits` replays and measures the five individually evidenced certificates from dirty recording groups. Both commands use the scratch paths in the archived records. |

The expected key-record labels were added after the original measurements.
They identify the pin file used for comparison. The separate production-key
test compares all eight key fields, and the closing verification checks both
saved proof objects on the identified verifier executable. Use
`python3 scripts/judgment-split-demo.py --build-tools` to record a clean
build commit and executable hashes before new measurements.
The closing [Cargo build receipt](audit-build.json) names all six binaries.

The frozen G4 count and compressed evidence index are retained as
g4-count.json and g4-evidence-index.ndjson.gz. They match the files at
e5f66f1 byte for byte. The current count.json and evidence-index.ndjson.gz
also consume the G6 sample and first-pass check. The strict count verifies
the new draws against their frames and the measured interfaces against the
pinned importer. The --calibrate-g4 mode reapplies the current cost model
to the original G4 selection. Its --check form compares the G4 recalibration
receipt without writing it. [G6 measurements and method](../recorder-search/method.md).
