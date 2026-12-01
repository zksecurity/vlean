# Evaluation-guard attacks are built by recording against opaque stand-ins and swapping in the genuine leaf

Status: Accepted

## Context

The evaluation-guard tests need certificates for declarations that the Lean kernel refuses because a `Nat` primitive guard fires (for example a `Nat.pow` with an exponent of 2^32 or more). The honest recorder is a port of the kernel, so it refuses those declarations too: it cannot produce the certificate a malicious prover would submit. Writing such certificates by hand is impractical, since they contain thousands of rows.

## Decision

Each guard corpus states its declarations over opaque stand-ins with the same type as the genuine definitions: `P` for `Nat.pow` in `tests/lean/NatGuardResidual.lean`, `NatGuardOrder.lean` and `NatGuardVerify.lean`, and `Uq`/`Fq` for the definitions `Ug`/`Fg` in `NatGuardVerify.lean`. Because a stand-in is opaque, the kernel and the recorder accept every declaration and the recorded derivation never evaluates the stand-in. The test then replaces the import of each stand-in by the import of the genuine leaf, taken from a donor declaration in the same corpus that uses the genuine definition, and changes the slot's kind and name to match. Nothing else changes.

The swap is valid because the stand-in and the genuine definition have the same type expression and the same axiom set: every typing row of the recorded derivation stays as recorded, and the only rows that can break are those that relied on the stand-in being opaque (`stuck-const`, `Shape` of an application headed by it). The result is exactly the certificate a prover would submit for the genuine declaration, and `tests/lean/NatGuardKernel.lean` and `NatGuardVerifyKernel.lean` record Lean 4.36.0's verdict on each genuine declaration, refused for every choice of hints where the test says so.

A variant in `nat_guards.rs` (`genuine`) does the same for corpora that declare copies `Nat.<op>X` of the primitives: renaming each copy to `Nat.<op>` gives the slots the genuine addresses, so K classifies them as the pinned primitives.

## Consequences

- A test can show both that the stand-in certificate is accepted (control) and that the genuine one is rejected, with the rejection attributable to the guard and not to an unrelated malformation.
- The swap drops `digest` rule rows, which assert the original addresses and would otherwise fail for the renamed slot.
- The same technique also shows the residual cases where K admits the genuine certificate while Lean refuses it (`docs/rules.md` section 7.4, "What it does not guarantee").

## Code
- `crates/vlean-circuit/src/tests/nat_guard_review.rs` `with_genuine_pow`
- `crates/vlean-circuit/src/tests/nat_guard_verify.rs` `swap`, `genuine`, `genuine_pow`
- `crates/vlean-circuit/src/tests/nat_guards.rs` `genuine`
