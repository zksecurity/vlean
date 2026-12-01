# The inductive interface fold is bound to the block's members by buses

Status: Accepted

## Context

A block's interface commitment folds the relative interface of each member in coordinate order,
and member addresses are derived from that commitment (`DESIGN.md` section 8.9). A prover could
rebuild the fold over another member list (skipping the recursor or a constructor, reordering, or
repeating a member) and re-derive every member address from the altered commitment, so that all
address-level checks remain consistent.

## Decision

Such a forgery is stopped only by the buses that bind the fold to the members, not by any local
constraint of the interface AIRs. Leaving the recursor out of the fold would leave its type and
rules free; leaving a constructor out leaves exactly `InterfaceFields` unbalanced. A recursor typed
for another inductive fails a lookup and also the group AIR's admission constraint. A sweep changes
every cell of the first live rows and of one padding row of each interface AIR and reports any
change that keeps every local constraint and every bus message.

## Consequences

The interface AIRs rely on the member-binding buses for soundness; removing one of them would let
an altered fold pass. Reordered and repeated folds are currently only printed, not asserted.

## Code
- `crates/vlean-circuit/src/tests/interface_binding.rs` `forged_fold`, `altered_interface_folds_are_rejected_by_the_member_binding`, `wrong_recursor_type_violates_the_admission_constraint`, `interface_cells_are_bound_by_constraints_and_buses`
