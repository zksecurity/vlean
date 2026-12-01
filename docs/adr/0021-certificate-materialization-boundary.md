# Materialization binds a frozen import boundary and fails closed

Status: Accepted

## Context
The recorder produces scoped events: rule rows whose fields are kernel arena handles, recorder array rows and export name handles (DESIGN.md sections 11.3 and 11.6). `crate::certificate` turns them into a `vlean-cert` certificate. The certificate is untrusted (DESIGN.md section 11.2). Even so, materialization must not silently produce a different statement from the one that was requested.

## Decision
- **Events carry raw handles. Boundary hashes and axiom sets are bound only at materialization.** An admission row carries a caller-owned axiom-set handle (`AdmittedDeclaration::axioms`). Materialization, and then the checkers, must bind its contents. Raw axiom-set handles are translated per slot when materializing.
- **The boundary is a frozen snapshot of export interfaces** (`Boundary`). Mutating `Env` after the snapshot cannot silently change an import's interface. `count_simple` refuses a constant whose interface differs from the boundary's.
- **Requested exports never become imports.** `emit_selected` checks exactly the named declarations, and every other addressed declaration is an explicit import (`Batch`: imports are the explicitly unselected dependencies). No fallback converts a requested export into an import.
- **Each requested digest is opened from a deterministic representative.** Several kernel arena nodes can denote the same positional wire node. Materialization picks one representative per wire node in a fixed order, so digest openings do not depend on hash-map iteration.
- **Scan predicates are syntactic and independent of recording.** `base_nodes` checks the syntax a scan target needs directly on the export terms. A recorder refusal therefore cannot change which declarations a scan targets.
- **Per-declaration certificates admit whole blocks.** `emit_supported_each` streams one independent conditional certificate per supported declaration or inductive member. Checking an inductive member admits its complete block within that certificate.
- **Lifetimes.** After materialization the certificate owns only wire ids, so recorder and kernel scratch can be rolled back. In `emit_batch` the caller supplies the external environment and owns the public constants. Private shadow members and scratch arena handles must live until the last unit has been materialized. `count_simple` consumes its `Env`, because search caches and the arena only need to last for one diagnostic. Its counts include the materializer's unique constructor-parent and digest openings.

## Consequences
A materialization bug shows up as a refusal or a checker rejection, not as a certificate for a different selection. Callers must keep the arena alive across a batch (see `admission-batch-state`).

## Code
- `crates/vlean-trace/src/certificate.rs` `Boundary`, `Batch`, `Batch::admit_unit`, `count_simple`, `emit_selected`, `base_nodes`, `emit_supported_each`, `emit_unit`, `emit_batch`, digest-opening representative selection
- `crates/vlean-trace/src/emission/admission.rs` module, `AdmittedDeclaration::axioms`
