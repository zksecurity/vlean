# A nested admission's private block must be a fresh private family, not an existing ordinary family

Status: Accepted

## Context

K checks a nested inductive by translating it into an auxiliary mutual family (the private or "shadow" block), admitting that family as an ordinary block, and restoring the public recursors from it (`docs/rules.md` section 9.3). The shadow-capture attack substitutes an existing public family for the private block. In `tests/lean/NestedShadowCapture.lean` there is an ordinary family `{CapS, CapA}`, a container `CapJ` whose constructor takes `CapS`, and a nested type `CapT` with `nest : CapJ CapT -> CapT`. The honest certificate admits `CapT` with a fresh private block in which `CapS` is an external type. If the prover instead makes `{CapS, CapA}` itself the private block, expansion leaves the `CapS` in the copied constructor alone, the family treats it as a recursive field, and restoration maps it to `CapT`. The published `CapT.rec` and `CapT.rec_1` would then differ from the recursors the kernel generates, and a downstream batch could prove false statements through them.

## Decision

The nested seal requires a `FamilySeal` with `private = 1` for its private block, each private family seal provides `PrivateFamilyUse` exactly once for the nested seal to consume, and the slot store and expression store carry `private` flags that every public term must clear (`SlotPrivate`, `ExprPrivate`, `ScopeClear`). An ordinary family used as a private block therefore fails twice: as a public family it has no private seal, and once marked private its members are mentioned by public terms that can no longer be cleared. The witness builder derives every `private` flag from the slot roles, so a test that changes a slot's role models a prover who sets the flags consistently everywhere; separate tests flip individual flag cells to model an inconsistent prover.

The forgery is built by renaming: the honest admission of an isomorphic analogue (`CapT2`) is renamed onto `CapT` over `{CapS, CapA}`. The renaming must be injective, and in particular the content-indexed store must never merge two free variables that carry equal data, since distinct free variables are distinct terms.

## Consequences

- The tests also check the cross-batch consequence: even if the forged batch were accepted, its recursor cores differ from the kernel's, so a batch importing them is valid only relative to imports no accepted batch exports (DESIGN.md section 5.2).
- Every new nested rule must keep private slots out of published terms; the `ScopeClear` premises are what makes the private family an internal device.

## Code
- `crates/vlean-circuit/src/tests/nested_shadow_capture.rs` `capture`, `Renaming`, `Stores`, the privacy mutation tests
- rules `adm-nested-block`, `nested-map-seal`, `adm-family-block` (`docs/rules.md` section 9.3)
