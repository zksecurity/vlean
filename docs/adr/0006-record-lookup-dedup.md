# One store record per (bus, id, gate) within an AIR

Status: Accepted

## Context
`Spec::record` reads a store row (expression, level, expression array, level array, slot, axiom set) by looking up `(id, payload...)` on the store's bus and adding payload columns. Rule AIRs often read the same identifier several times under the same gate, and each read costs columns and one interaction per row.

## Decision
While a rule spec is being constructed (between `Spec::new_rule` and `Spec::finish_rule`), `Spec::record` caches records on the store buses `Expr`, `Level`, `ExprArray`, `LevelArray`, `Slot` and `AxiomSet`, keyed by bus, normalized id expression, gate and payload width. A repeated read returns the payload columns of the first lookup and adds no interaction. This is sound because store identifiers are unique (DESIGN.md section 8.4): an id determines exactly one store row, so a projection of the payload is the same whichever lookup supplied it. Other buses are not cached, because their facts are not functions of the key.

The scheme stays sound if a deduplicated read is later restored as its own lookup: the extra lookup carries the same message as the existing one, and is absorbed by the free multiplicity of the store row that already provides it, so no new provider row is needed.

## Consequences
The cache is a construction-time artefact (`finish_rule` clears `record_cache`) and does not change the AIR's meaning. Adding a bus to the cached list requires that its key be unique in the providing store.

## Code
- `crates/vlean-circuit/src/air.rs` `Spec::record`, `Spec::record_cache`
