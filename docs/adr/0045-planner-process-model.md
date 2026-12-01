# The planner forks copy-on-write workers from a single-threaded supervisor

Status: Accepted

## Context

Planning shares one loaded export across singleton recording, cuts and chunk packing by forking
worker processes that inherit it copy-on-write (DESIGN.md §10.10). `fork` is only safe in a
single-threaded process, Rayon spawns threads, Linux process semantics (parent-death signals,
`SIGCHLD`, `/proc/self/task`, cgroup accounting) shape what the coordinator can observe, and
recordings can be compute-bound for many minutes.

## Decision

- **Fork preconditions.** The `unsafe` planning entry points (`plan_selected_forked`,
  `plan_selected_in`, the crate-internal `plan_selected_locked`, `prepare_worker`) require the caller
  to own a single-threaded process until workers have forked. `plan_selected_locked` additionally
  requires the caller to hold the run lock; the workflow supervisor holds it through the scoped
  worker. Callers that pass no worker limit never fork.
- **Scoped Rayon pools.** Coordinator trace workers, native trace measurement and cuts run in scoped
  Rayon pools with fixed stacks, so no Rayon thread outlives selection and the main thread can later
  fork packing jobs. Emission runs serially on the fixed planner stack so the recorder entry frame is
  identical for every caller and never borrows the caller's Rayon pool while it is joining.
- **Before forking.** The pinned kernel keygen is serial, so its cost model is built once and shared
  before any fork. Joined threads can briefly remain in `/proc/self/task`; the coordinator waits
  until it is single-threaded again. `SIGCHLD` is reset to default so wait statuses are retained even
  if the launcher ignored it. Bridge threads that relay worker replies start only after every fork.
- **In the child.** Linux clears the parent-death signal on fork, so each child sets
  `PR_SET_PDEATHSIG` and then checks `getppid` for a racing exit. It sets `oom_score_adj` to 1000 so
  the kernel kills an isolated recording before the coordinator, disables core dumps, runs Rayon on
  the current fixed-stack thread, and redirects stderr to `/dev/null` so diagnostics never interleave
  with the planner; required job errors travel over the socket. Worker CPU is read with
  `RUSAGE_SELF`, which includes the child's recorder thread.
- **Liveness.** Jobs have no computation deadline. When the event stream is quiet the coordinator
  checks the kernel stop state of each worker to detect a stopped process. Terminating a worker
  shuts its socket down so the bridge wakes regardless of child exit or a partial reply; a terminal
  frame that arrives for an already-reclaimed worker is ignored. A failed writer is retired and
  reaped before the caller may discard its staging directory.
- **Shared write latch.** Certificate cache writers share a failure-report socket inherited by every
  fork. The first failure stays queued until all writers have stopped, so every process observes the
  latch by polling it.
- **Memory headroom.** Headroom is the lower of host `MemAvailable` and every ancestor cgroup's
  `memory.max - memory.current`, counting `inactive_file` pages as reclaimable because the cgroup
  reclaims cached file pages as workers fault in anonymous memory.

## Consequences

Planning parallelism costs no extra export loads, at the price of strict threading discipline in
the coordinator. Any new thread started before a fork, or any new Rayon use outside a scoped pool,
breaks the safety contract of the unsafe entry points.

## Code
- `crates/vlean-plan/src/select.rs` `plan_selected_forked`, `plan_selected_in`, `plan_selected_locked`, `on_planner_pool`, `Source::emit`, `select_forked`
- `crates/vlean-plan/src/select/fork_workers.rs` `ProcessPool`, `Worker`, `WorkerUsage`, `wait_for_coordinator_threads`, `memory_headroom_mib`
- `crates/vlean-plan/src/select/singleton_workers.rs` pool start and `fill`
- `crates/vlean-plan/src/pipeline/certificates.rs` `writes_enabled`
- `crates/vlean-plan/src/workflow.rs` `prepare_worker`
- `crates/vlean-plan/tests/common/planner_fixture.rs` `run`
