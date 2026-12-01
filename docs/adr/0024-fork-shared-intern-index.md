# Intern indexes split into a frozen input table and a per-worker scratch table

Status: Accepted

## Context
Coverage workers fork after loading a large export, and the expression index alone can have millions of buckets. If a worker inserted into that shared hash table, copy-on-write would duplicate it in every worker.

## Decision
`InternIndex` holds an optional immutable input table and a scratch table. `Store::separate_input_index` freezes the loaded export's expression, level-list, literal and level indexes into the input table, which stays on shared read-only pages after `fork`. Hash insertions made while checking each declaration touch only the small scratch table. Lookups check scratch first, then input. Rollback across the split still works for callers holding a checkpoint older than the freeze, because `remove` falls back to the input table.

## Consequences
Per-worker memory stays proportional to the scratch state, not to the export. Code that mutates the input table after freezing breaks the sharing.

## Code
- `crates/vlean-trace/src/expr.rs` `InternIndex`, `Store::separate_input_index`
