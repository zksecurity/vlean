# Recorder state is journaled in nested transactions; kernel state is not

Status: Accepted

## Context
The recorder searches by attempt and rollback (DESIGN.md section 11.3). The witness state has to be undone exactly when a branch fails. Kernel arenas and caches belong to the deciding port, and they must survive branch failures.

## Decision
- **Cheap checkpoints.** A checkpoint copies only the parameter scope and the lengths of the buffers and journal. Undo work is proportional to the mutations made after the mark.
- **Children keep undo records.** A successful child transaction keeps its undo records for a possible rollback of its parent. Only the outermost commit releases them.
- **Error classes.** `atomic` makes public low-level operations atomic on error. Inside a transaction the caller owns failure handling, and speculative alternatives use `attempt`. `alternative` rolls back a failed search branch but never hides an operational error.
- **Only witness state is transactional.** `TypeChecker::recording_transaction` keeps recording enabled while nested hooks run. Kernel arenas and caches survive a rollback. The checker takes the recording out while a hook runs, and nested search transactions may still undo part of the per-hook scope set.
- **Refusals survive rollback.** A stuck application or projection has no `Red` provider to keep, but its refusal (which says where normalization stopped) survives the rollback of the speculative witness rows. A reduction is memoized only when it finished without a pending refusal.
- **Stuck-reduction map.** `TypeChecker::stuck_reductions` is enabled only by the reconstruction oracle for one simple admission. That oracle's declaration environment, parameter scope and arena handles are fixed, so keying the map by `(E, Reduction)` is sound.

## Consequences
Code that mutates recorder state outside the journal breaks rollback. Kernel-side caches must never hold witness data.

## Code
- `crates/vlean-trace/src/emission/rollback.rs` module, `commit`, `alternative`, `atomic`
- `crates/vlean-trace/src/emission/scopes.rs` hook scope collection
- `crates/vlean-trace/src/emission/typing.rs` refusal handling in reduction
- `crates/vlean-trace/src/tc.rs` `recording_transaction`, `TypeChecker::stuck_reductions`
