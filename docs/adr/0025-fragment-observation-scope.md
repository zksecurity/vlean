# Fragment observations cover the whole native attempt and exclude recorder search

Status: Accepted

## Context
`fragment.rs` reports, for each declaration, which kernel operations outside the base catalogue the native port executed (DESIGN.md section 11.6). Checking an inductive block creates several short-lived type checkers, and the recorder runs its own speculative search.

## Decision
Observations are collected in a thread-local set that is scoped to the entire native attempt (`observed_gaps`), including every checker the block creates. Recorder search is never mixed in. Covered kernel operations are included only for native surveys (`observed_kernel_steps`). Emission scans keep the smaller vocabulary of uncovered operations (`docs/rules.md` section 13), so that their results can be compared with each other.

## Consequences
Fragment labels describe what the native attempt executed, not what a certificate needs.

## Code
- `crates/vlean-trace/src/fragment.rs` `observe_gap`, `observed_gaps`, `observe_kernel_step`, `observed_kernel_steps`
