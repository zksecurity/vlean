# Axiom-set unions deduplicate by digest and prefer an opened id

Status: Accepted

## Context

Stores allow duplicate nodes, so the axiom-set store can hold several ids with the same digest, some opened (with their address list) and some unopened. Computing the union of several sets needs the address lists of all non-empty members.

## Decision

`Stores::axiom_union` drops empty sets, sorts the rest by digest, and keeps one id per digest. When several ids share a digest it keeps one whose address list is opened, if any. A union of a single set returns that set's digest without opening it.

## Consequences

A certificate can reference an unopened copy of a set as long as an opened copy with the same digest takes part in the union. The union result depends only on digests, not on which ids the prover used, matching the circuit after repacking (DESIGN.md §11.14).

## Code
- `crates/vlean-refcheck/src/stores.rs` `Stores::axiom_union`
