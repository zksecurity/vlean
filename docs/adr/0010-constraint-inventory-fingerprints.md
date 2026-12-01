# Constraint deletions are detected by per-member inventories and evaluation fingerprints, not by the verifying key alone

Status: Accepted

## Context

OpenVM keygen interns equal polynomials and deduplicates identical constraints. The verifying
key therefore does not say which source assertion produced which constraint node, and deleting an
assertion that is implied by, or identical to, another one leaves the key unchanged. An
identically zero equation is invisible in any evaluation. Tests that want to notice the deletion
of any single assertion (a regression guard against weakening a rule) cannot rely on comparing
keys or on running honest traces.

## Decision

- The group tests re-derive each group's constraints symbolically, in assertion order, and intern
  them the way keygen does. The resulting nodes must be exactly the key's own nodes and their set
  must be exactly the key's constraint set; this gives the key node of every constraint in the
  order of `Group::labels`.
- Per-member inventories count individual constraint and interaction entries before keygen
  deduplicates identical polynomials, so the deletion of an implied or duplicate assertion is
  detected. Each inventory entry records the actual number of closed lookup ports of the member
  (for example both type and value, and both matched template operands).
- Deletion probes evaluate every emitted polynomial and signed interaction of the affected AIRs on
  fixed pseudo-random field rows (and, for the judgment boundary, on first, interior and last
  windows). Removing a root leaves the other DAG node values unchanged, so the probe compares the
  nonzero residual set and the signed balance of each (bus, weight, payload) and requires every
  individual deletion to change the recorded field sum. Every deletion is restored before the next
  probe. An identically zero equation is observable only in the inventory.
- The quotient and string oracle reads a member's serialized row verbatim in layout order, so a
  malformed advice cell is read as is and dependent columns need not have honest values; the
  serialized layout and full message sequence independently check which identifiers coincide.

## Consequences

Any single deletion of a member assertion changes either an inventory count or a fingerprint.
Inventories and fingerprints must be re-recorded when a rule legitimately changes.

## Code
- `crates/vlean-circuit/src/tests/groups.rs` `label_nodes`, `quotient_member_constraint_and_interaction_inventory`
- `crates/vlean-circuit/src/tests/groups/quotient_string.rs` (module), `quotient_and_string_single_deletions_change_the_rule_equations_or_messages`
- `crates/vlean-circuit/src/tests/judgment_boundary.rs` `judgment_boundary_inventory_fingerprint`, closed-lookup port counts
