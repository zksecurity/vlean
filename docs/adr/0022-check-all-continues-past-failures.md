# Native surveys add failed declarations so dependents are still checked

Status: Accepted

## Context
`check_all` runs the port over an entire export, as `environment::add` would, to measure acceptance. If one declaration failed and the survey stopped, or left it out, every dependent would also fail, and the report would no longer show which declarations fail on their own.

## Decision
Each declaration is checked in order and then added to the environment. A failing declaration is reported and still added, so that its dependents can be checked, with two exceptions:
- A failed declaration never replaces an already checked constant of the same name.
- A failed quotient constant is never added, because the kernel's `add_quot` installs nothing when it fails. Quotient reduction therefore stays disabled.

`check_all_with_fragment_report` also records the excluded kernel operations each declaration executed. Those labels do not affect acceptance.

## Consequences
A survey's per-declaration verdicts assume that the declaration's dependencies are trusted. Those verdicts do not certify the environment as a whole.

## Code
- `crates/vlean-trace/src/lib.rs` `check_all`, `check_all_with_fragment_report`, `check_all_impl`
