# Only reproducible kernel or budget refusals count as declaration failures

Status: Accepted

## Context

Partial proving excludes a unit, and its dependents, only when the failure belongs to the
declaration (DESIGN.md §10.10). Operational failures (signals, cgroup kills, I/O, internal
invariants) must abort instead, or an environment problem would silently shrink the publication.
Failures also cross process boundaries between selection workers and the coordinator, and between
K scopes and the supervisor.

## Decision

- During emission, recording has already checked the declaration, so only `BudgetLimit`,
  `UncoveredDeclaration` and kernel errors whose refusal is an identified unsupported rule count as
  declaration refusals. Any other emitter error is an invariant violation that aborts the run.
- Selection workers serialize refusals as an explicit `WorkerRefusal` (budget or uncovered) so the
  coordinator preserves the serial path's distinction between expected refusals and internal errors.
  Every other worker failure uses the transport's serial retry path.
- `KernelFailure` is raised only by trace construction, proving and native verification of the K
  proof. A batch with a single declaration whose K job failed is retried in a fresh scope, and is
  excluded only if that retry also returns `KernelFailure`. Signals, cgroup failures and I/O errors
  never qualify.

## Consequences

Exclusions are reproducible and attributable to the declaration. A flaky host fails the run
rather than producing a smaller, apparently successful partial publication.

## Code
- `crates/vlean-plan/src/select.rs` `declaration_refusal`, `WorkerRefusal`
- `crates/vlean-plan/src/pipeline.rs` `KernelFailure`
- `crates/vlean-plan/src/workflow.rs` `run` partial K recovery
