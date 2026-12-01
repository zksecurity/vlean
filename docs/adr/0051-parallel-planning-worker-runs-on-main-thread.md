# Parallel planning workers run on the process main thread

Status: Accepted

## Context

Most `vlean` commands run their work on a spawned thread with a large stack. The scoped planning
workers (`plan`, `recover-plan`) with more than one worker fork further processes; this is only
sound while the process is single-threaded at each fork, and `vlean_plan::workflow::prepare_worker`
is `unsafe` with that precondition.

## Decision

When a parallel planning worker is selected (`WorkerLimit::from_env` requests more than one
worker and the supervisor's main-thread stack is usable), `main` does not spawn a command thread.
It calls `run` directly on the original OS thread, wrapped in `catch_unwind` so that a panic is
still reported as a command failure. This is what makes the `SAFETY` argument at the
`prepare_worker` call hold: the worker runs on the main thread and has started no other threads.

## Consequences

The parallel planner runs on the main thread's stack rather than on the enlarged command thread
stack, so it is only selected when that stack is usable; otherwise planning falls back to serial
mode on the large-stack thread.

## Code
- `crates/vlean-cli/src/main.rs` `main`
- `crates/vlean-plan/src/workflow.rs` `prepare_worker`
