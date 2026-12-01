# Circuit rejection tests isolate each mutation so the rejection is attributable to the targeted check

Status: Accepted

## Context

The kernel circuit's negative tests (forged certificates, mutated trace cells, deleted
constraints) are only meaningful if the rejection they observe comes from the check under test.
A mutated trace is easy to reject for an unrelated reason: the honest witness generator refuses
an unprovided lookup before any AIR sees the row; a downstream consumer of a mutated fact fails
on an equality premise; a stale explicit digest row disagrees with a recomputed commitment; or
an unrelated constraint fails first. The OpenVM AIR debugger also reports a generic LogUp panic
rather than the bus that failed to balance. A test that merely asserts "rejected" therefore says
nothing about which constraint is load-bearing.

## Decision

Every rejection test is built so that exactly one check can account for the rejection:

- **Permissive witness generation.** Adversarial certificates are turned into traces by the
  witness generator in its permissive mode, which keeps lookups that have no provider, so that the
  rejection is the AIRs' and not the honest witness generator's. The reference checker's view of
  the same certificates is tested separately (`crates/vlean-refcheck/tests/adversarial.rs`).
- **Unconsumed copies.** A row is mutated on a spare copy of an honest row (for example a second
  `open-tele-snoc` row, or a single-field copy of a level rule row appended to the certificate)
  that no other row consumes. Nothing but the row's own constraints and its own lookups can then
  reject it, and a surviving copy has locally valid constraints and provided premises.
- **Greatest consistent set.** For the single-field level mutants, survival is defined as
  membership in the greatest set of rows that satisfy their constraints and whose lookups are
  provided by rows of the set, with provider multiplicities free. It is computed as a fixpoint over
  per-row constraint failures, lookups (positive counts) and provisions (negative counts).
- **Recomputed dependent cells.** When a forgery changes data that feeds a commitment, the
  explicit `digest` rows are dropped so that the witness recomputes every block, member and
  recursor digest from the changed store; a stale digest assertion would otherwise reject on its
  own. Likewise, cells that honestly depend on a mutated cell (auxiliary products, split limbs,
  multiplicities) are recomputed as an honest prover would, so that only the targeted relation (for
  example range membership) distinguishes the row from an honest one. The bounded-maximum test
  runs the real symbolic gadget with the fixed range table's exact membership predicate and never
  asks the witness to repair a cell.
- **Below-the-API forgeries.** Where a wire certificate cannot express the attack (a definition
  flag set on a non-definition opening, an expression judgment header with a nonzero offset that
  the public hash API refuses), the test edits the trace or builds the header directly, so the
  AIR's independent guard is exercised rather than the encoder's.
- **Named failures.** Because the debugger's LogUp failure is generic, tests check the actual
  nonzero signed multiplicity of the named bus in the completed matrices, and assert the exact
  missing tuple in addition to running the debugger. A mutation is selected from an honest
  independent probe before the negative row is examined, so a different failed port cannot satisfy
  the negative. When a guard reads two sources (for example `RecData` and the major's family data),
  they are swapped one at a time so an unrelated private lookup cannot account for the rejection.
- **Three-way group checks.** A selector-group mutation is checked by the concrete evaluator
  `Group::failures` (which mirrors `eval`), by evaluating the verifying key's production constraint
  set on the mutated row (naming failing constraints through `Group::labels`), and by the debugger on
  the whole trace. Independently, every honest member row must satisfy the member's original
  standalone constraints read through the layout with `valid = 1`, and corrupting one member column
  must break the standalone constraints exactly when it breaks the group's.
- **Concrete evidence only.** The opt-in port-coverage audit reports a port if it participates in a
  nonzero signed message sum of a concrete rejected trace. This is evidence about that trace, not
  about removing the port in isolation. Starting from a debugger-accepted trace it increments one
  cell at a time (only the mutated row and its predecessor can change a global sum) and keeps one
  rejected witness per new residual. Because an inactive member or a zero multiplicity can hide an
  equation from every single-column mutation, the audit touches a member's inputs together and then
  restores each field whose change is unnecessary for the residual. The direct probes evaluate
  concrete rows against the polynomial and interaction programs of production keygen.

## Consequences

Each negative test pins a specific constraint or bus, so deleting or weakening that check makes
the test fail rather than pass for another reason. The cost is test code that reaches below the
public APIs (trace edits, hand-built headers, permissive witnesses), which must be kept in step
with the circuit layout.

## Code
- `crates/vlean-circuit/src/tests/adversarial.rs` (module)
- `crates/vlean-circuit/src/tests.rs` `step_rows_*` tests using a spare `open-tele-snoc` row, the Nat literal unused-copy mutations, the opening-flag trace edit, and the `omit_rec_digest` / digest-dropping forgeries
- `crates/vlean-circuit/src/tests/inductive_interfaces.rs` mismatched-commitment forgery
- `crates/vlean-circuit/src/tests/bounded_maximum.rs` (module)
- `crates/vlean-circuit/src/tests/groups.rs` (module), `group_rows_agree_with_the_standalone_member_constraints`
- `crates/vlean-circuit/src/tests/groups/quotient_string.rs` (module oracle)
- `crates/vlean-circuit/src/tests/judgment_boundary.rs` `reject_trace`, the closed-lookup port tests, the nonzero-offset header forgery
- `crates/vlean-circuit/src/tests/judgment_boundary/coverage.rs` (module), `probe_cells`
- `crates/vlean-circuit/src/tests/judgment_boundary/direct.rs` (module), `lookup_port`
- `crates/vlean-circuit/src/tests/level_regressions.rs` single-field level mutant sweep, `fixpoint`
- `crates/vlean-circuit/src/tests/level_regressions/guard_privacy.rs` `stuck_fact`
