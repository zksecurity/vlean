# Some witness cells are intentionally free, and mutation sweeps enumerate them

Status: Accepted

## Context

Cell-level mutation sweeps change one trace cell at a time and expect a rejection. A few cells
are not determined by the row's statement and may take several values on an honest row without
affecting soundness. A sweep must distinguish these from genuine under-constraint.

## Decision

The following cells are accepted as free; each is free because the value it would pin carries no
meaning on that row:

- **Zero-test inverses.** A zero test uses `x * z = 0` and `x * inv = 1 - z`. At `x = 0` these
  leave `inv` free. In the expression store this applies to the selected kind's difference (zero
  by definition) and to the binder zero test when the body has a zero bound (a closed body). `APP`
  disables both binder zero-test equations.
- **Bounded maxima at a tie.** An ordinary maximum permits either boolean selector when the two
  operands are equal; both prove the same maximum.
- **Inactive paths.** Cells of inactive paths have zero lookup counts and contribute nothing to
  active equations; some are operands of an ungated product whose cofactor is zero on that row
  (for example `choose` in `choose * (a - b)` at an inactive tie). Padding rows disable kind and
  lookup gates, so only unconditional products and flags still bind cells.
- **Unused staging evidence.** A constructor-free block never reads the staged type of its
  recursor (the recursor type mentions only the inductive type), so its `nested-stage` row is
  unused evidence: re-pointing it at the other staged slot, or moving it inside the interval, is
  still a valid derivation. These are the only survivors of the recursor-evidence field sweep.

## Consequences

Sweeps carry explicit exception lists, and any surviving mutation outside them is a failure. The
lists are tied to the concrete row layout of the fixtures.

## Code
- `crates/vlean-circuit/src/tests/mutation_sweep.rs` `active_exception`, `inactive_exception`
- `crates/vlean-circuit/src/tests/binary_expression.rs` binder zero-test skip
- `crates/vlean-circuit/src/tests/bounded_maximum.rs` tie case
- `crates/vlean-circuit/src/tests/level_regressions.rs` `recursor_evidence_field_mutations_preserve_only_unused_staging_facts`
