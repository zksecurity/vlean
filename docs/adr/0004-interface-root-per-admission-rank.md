# Each public inductive admission rank has exactly one interface root

Status: Accepted

## Context
Inductive admissions publish an interface commitment for their public members (`inductive-interfaces`, `docs/hashing.md` `BLOCK_INTERFACE`). Point admission spans can be shared between admissions, so a span alone does not identify which admission an interface fold belongs to.

## Decision
The root row of the `interface` AIR is keyed by admission rank, and the root rows are constrained by `Spec::sequence` on that rank: valid rows form a prefix with strictly increasing, range-checked ranks. Each root looks up `InterfaceAdmission(rank)` and starts and closes exactly one `InterfaceFold` chain (`provide_once`). Strict increase makes the rank a unique key, so every public inductive admission rank has one interface root of its own, and two admissions sharing a span cannot share or swap interface commitments.

## Consequences
A prover cannot supply two different interface roots for one admission or reuse one root for two admissions. The root rows must be emitted in rank order.

## Code
- `crates/vlean-circuit/src/interface.rs` `interface` (root branch)
