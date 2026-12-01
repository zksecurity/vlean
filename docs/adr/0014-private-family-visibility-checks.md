# Private auxiliary families are kept out of public reasoning by dedicated visibility lookups

Status: Accepted

## Context

A nested inductive is checked through an auxiliary block admitted with private slots
(`DESIGN.md` section 8.9). Several rules read data of a family or its constructors, and some of
them would be unsound or diverge from the kernel if applied to a private family, which has no
kernel environment entry.

## Decision

- The nested container group does not read the target's type: a sealed nested admission uses only
  private targets, whose types the private family's own admission checks. The import binding of a
  container parameter's type is therefore enforced elsewhere (an unbound type is rejected by the
  nested-site AIR, not by the group).
- The merged Nat guard rules (`stuck-*`, `normal-partial-rec`) read recursor data of public
  members only. A partial application of a public recursor is `Normal`; the same row about the
  recursor of a private auxiliary family is refused by the `SlotPrivate` lookup alone (and by the
  reference checker). The guard reads `RecData` and the major's family data separately, and each
  carries its own visibility requirement.
- `CtorOf` requires matching visibility, so a forgery that names a private constructor must also
  use a private family; both lookups reject it, even though the reference checker's replay stops at
  the family check first.

## Consequences

Private slots cannot leak into public `Normal`, `Red` or constructor facts through the reduction
guards. Each rule that reads family data must carry the corresponding visibility lookup.

## Code
- `crates/vlean-circuit/src/tests.rs` nested container parameter binding test
- `crates/vlean-circuit/src/tests/level_regressions.rs` `partial_recursor_guard_rejects_private_recursors`
- `crates/vlean-circuit/src/tests/level_regressions/guard_privacy.rs` `stuck_fact`, the `CtorOf` forgery
