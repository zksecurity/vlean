# Trace generation derives bus multiplicities from the verifying key's own interactions

Status: Accepted

## Context

Every AIR sends and receives on buses through symbolic interactions. Trace generation must fill
provider multiplicity columns so that every bus balances. Re-implementing each AIR's message
formulas in the witness generator would duplicate the circuit and could drift from it.

## Decision

Trace generation fills every column except provider multiplicities, then evaluates the
interactions read back from the verifying key's symbolic constraint DAG on the concrete rows:

- Evaluation walks the DAG in node order. The verifying key stores nodes in topological order, so
  every operand precedes its consumer; computing the needed subset is a single reverse scan, and
  evaluation is a single forward pass per row.
- Lookups are the interactions with `count_weight` 1; their messages and non-zero counts are
  summed per `(bus, message)`.
- Providers must have count `-column` (a negated main-trace column) and `count_weight` 0; anything
  else panics. Provider columns are zeroed before evaluation, then the whole looked-up count for a
  message is placed on the first eligible providing row, visiting AIRs in order and rows in order,
  and the message is removed from the pending counts. Provider rows whose message nobody looks up
  keep zero. Messages still pending afterwards have no provider, which is how an incomplete or
  tampered derivation is detected before proving.
- A variant takes an eligibility predicate `(air, interaction, row)`, so that AIRs whose rows
  serve several rules (selector groups) only receive a count on rows where the provider's message
  belongs to that rule.
- The spike's witness builder fills all ordinary columns, runs a hook (negative tests tamper with
  traces there), builds the Poseidon2 table from the looked-up compressions, then assigns all
  multiplicities from the interactions, returning the traces and the unprovided lookups (empty
  for an honest derivation).

This code is untrusted: a mistake costs completeness (a valid derivation fails to prove), never
soundness, because the circuit's constraints and bus balance are checked by the verifier.

## Consequences

The witness generator stays consistent with any change to an AIR's interactions without edits.
Callers that build tables incrementally must count each trace exactly once.

## Code
- `crates/vlean-spike/src/interactions.rs` `dependencies`, `collect_lookups`, `count_table`, `assign_multiplicities`, `assign_multiplicities_where`
- `crates/vlean-spike/src/kernel/witness.rs` `Builder::build_traces`
