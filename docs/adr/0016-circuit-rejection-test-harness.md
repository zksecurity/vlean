# Rejection tests drive the AIRs and the prover directly, not only through the honest witness builder

Status: Accepted

## Context

A rejection test must show that the circuit itself refuses a malformed certificate. The honest witness builder and the CPU prover both have early checks of their own: the builder refuses noncanonical inputs before hashing, the prover's debug build asserts constraint sums, and the verifier's first failing check depends on the transcript. If a test relied on those, it would pass even if the AIR lacked the constraint under test. Some boundaries (the 128 MiB numeral limit, the 2^32 power exponent) also produce witnesses far too large for a unit test.

## Decision

- Mutated certificates are laid out even when some lookups have no provider, so that the AIR debugger or the prover itself meets the violated constraint or unbalanced interaction, and the test asserts which AIR or bus refuses.
- When the honest builder refuses an input before it reaches the trace (for example a noncanonical literal digit), the test builds the honest trace and applies the identical substitution directly to the corresponding AIR row.
- Proving-path tests accept any `BatchConstraintError` after a public value changes: the change alters the Fiat-Shamir transcript before the batch checks, so which check fails first varies with the prover's grinding witness. In debug builds the CPU prover panics with "Zerocheck sum is not zero" on a violated constraint; that panic counts as the prover refusing.
- Boundary tests use the smallest witness that reaches the boundary: the numeral word-boundary test drives the producer with only the literal header rows, since the length and top digit determine the word count, so the 128 MiB tail is never materialized; and the power exponent-boundary test uses base one, so the whole square-and-multiply chain stays small.

## Consequences

- A test failure points at a missing constraint rather than at a builder check that happens to mask it.
- Header-only and base-one tests cover the boundary arithmetic but not the bulk rows; those rely on the ordinary-size tests of the same rules.
- Assertions on the exact verifier error are deliberately loose; the AIR debugger assertions are where the specific constraint is pinned.

## Code
- `crates/vlean-circuit/src/tests/proving.rs` the proof-rejection helpers and the `PhaseA` altered-export case
- `crates/vlean-circuit/src/tests/natural_mutations.rs` the noncanonical-digit mutation, `literal_typing_and_reductions_at_the_word_boundary`
- `crates/vlean-circuit/src/tests/negative_nat_certificates.rs` `power_word_budget_includes_the_endpoint`
- `crates/vlean-circuit/src/tests/nested.rs` `Mutations::traces`
