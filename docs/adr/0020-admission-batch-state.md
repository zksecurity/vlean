# A recording batch pins the kernel arena and installs native members last

Status: Accepted

## Context
A `Recording` collects rows for several admissions in one batch. Its rows hold kernel arena handles until materialization, so the arena they point into must not change underneath them. Admission also adds members to `Env`, and a failed witness must not leave half-admitted members behind.

## Decision
- **Fresh checker, persistent recording.** `admit_declaration` checks and admits one declaration with a fresh `TypeChecker`, so search caches reset per declaration, while ranks and memos persist across the batch. The declaration is added to the environment only on success.
- **Arena retention.** The kernel arena must stay alive until materialization. `ArenaRetention` records the arena's identity token, its sizes and its rollback revision. Holding the identity tokens also stops a replacement arena from reusing their addresses. Each later admission rejects arena rollback, shrinkage or replacement since the last stamp.
- **Re-stamping after own rollback.** Block admissions run native checks that roll back their own scratch suffix. That advances the arena's rollback revision even though every earlier recorder handle survives. After validation, only the admission's own block check can have rolled back, so the admission stamps retention again once it finishes (`admit_empty_inductive`, `admit_direct_inductive`, `admit_inductive_family`, nested compilation).
- **Native admission comes last.** `crate::inductive::add_inductive` runs after the witness rows are recorded. A witness failure therefore never leaves members installed. A provider test caps the row budget so that a reordering that moved the native check ahead of recording would be detected.

## Consequences
Any code that rolls back the store during a batch must either be the admission's own block check or invalidate the batch. Stamping again anywhere else would hide a real use-after-rollback (see issue #52).

## Code
- `crates/vlean-trace/src/emission/admission.rs` `Recording::admit_declaration`, `admit_empty_inductive`
- `crates/vlean-trace/src/emission/inductive.rs` `admit_direct_inductive`
- `crates/vlean-trace/src/emission/family.rs` `admit_inductive_family`
- `crates/vlean-trace/src/emission/nested.rs` native nested check before `admit_nested`
- `crates/vlean-trace/src/expr.rs` `ArenaRetention`, `Store::retention_stamp`
- `crates/vlean-trace/src/emission/providers.rs` row-cap admission-order test
