# Deriving the focused records

| Record | Inputs and calculation |
|---|---|
| `proof-topology.json` | From each durable `proof/plan.json`, enumerate the nodes in order and retain their batch, layer and child indices. A Link leaf reaches one physical batch. A parent reaches the union of its children. |
| `proof-summary.json` | A target owns the physical batches for its unit and the Join workers within its Rearrange subtree. The other workers compose the root or establish prerequisites. |
| `hard-cut-costs.json` | Each corresponding `unit-*.json` carries the measured whole and individual piece costs under `native`. Sum each cost column across pieces and retain the source store sizes, costing scope and native glue time. |
| `small-table-padding.json` | Use `target/release/examples/judgment_cut CERT cost` on the original recorded unit and `target/release/examples/judgment_cut PLAN piece-costs` on both durable plans. Extract small-table allocation and inactive-selector cells for the whole and each target piece, then sum pieces within their own unit. |
| `26605-cut-comparison.json` | The first deadline is in `initial-cut-deadlines.json`. The instrumented stride, unique-consumer and inclusive-size trials are `26605-profile.log`, `26605-shortlist.log` and `26605-cones.log`. The final pair score is measured on the same certificate in the 26605 native record. |
| `id-proof.json` | A 12-row PhaseA invocation of the original small driver selected idProof. Its run, verifier and proof digest are archived. The four-row useAxiom fixture subsequently became the default small demonstration. |

The frozen G4 count and compressed evidence index match `e5f66f1`.
The later count includes the [G6 sample](../recorder-search/method.md).
See the [Cargo build receipt](audit-build.json) for the binaries used.
