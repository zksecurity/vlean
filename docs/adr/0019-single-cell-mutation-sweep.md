# Guard rules are checked by a single-cell mutation sweep that forbids changing a provided fact

Status: Accepted

## Context

The evaluation-guard and normality rules (`stuck-*`, `nat-safe-*`, `shape-*`, `normal-*`, `defeq-*-ev`, `red-delta-nat-*`, and the rules that consume them) are soundness-critical: a row that could provide a different fact than its premises justify would let a prover certify a comparison the kernel never makes. Targeted mutations only cover the attacks someone thought of.

## Decision

For honest certificates of the guard corpora, the tests take up to two rows of each listed rule and, for every column, try three replacement values (the value plus one, zero, and a large field element). Each change is classified by its worst observable effect, evaluating the row's constraints on the row and on the previous row (whose transition constraints read it) and comparing the bus interactions before and after:

- **Constraint**: some constraint of the row or of the previous row fails.
- **Lookup**: constraints hold and some lookup of the row changes, so it now needs a different provider.
- **Multiplicity**: constraints hold and only a provider's multiplicity changes.
- **Free**: nothing observable changes.
- **ProvidedMessage**: constraints hold, no lookup changes, and a message the row provides changes.

Lookups and providers are told apart by their count: a lookup counts 0 or 1, and a provider counts minus its multiplicity (DESIGN.md section 8.1). The test asserts that no cell ever produces `ProvidedMessage`: every change either fails a constraint, needs another provider for a lookup, changes only a multiplicity, or is inert. So no row of these rules can be made to provide a fact other than the one its lookups justify.

## Consequences

- The sweep checks the property on the actual symbolic constraints of the verifying key, so it catches a missing binding between a provided field and the looked-up fields regardless of which attack would exploit it.
- It is a single-cell sweep: coordinated changes to several cells are covered only by the targeted mutation tests.
- The sweep must list every rule it is meant to cover and asserts that each was reached, so a fixture change that stops exercising a rule fails the test.

## Code
- `crates/vlean-circuit/src/tests/nat_guard_review.rs` `Effect`, `cell_effects`, `guard_rule_cells_cannot_change_a_provided_fact`
- `crates/vlean-circuit/src/tests/nat_guard_verify.rs` `Effect`, `cell_effects`, `further_guard_rule_cells_cannot_change_a_provided_fact`
