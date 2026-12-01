# Proof and planning workers run in bounded scopes with crash-safe, lock-guarded state

Status: Accepted

## Context

The pipeline runs each heavy stage (certificate emission, K, link, join, planning) in a separate
memory-limited systemd scope launched by a supervisor that holds the work directory's run lock
(DESIGN.md §7.8, §10.10). Runs can be interrupted at any point, resumed, or killed by the cgroup, and
the caller may replace the export file during a run.

## Decision

- **Artifacts only after validation.** A job writes its artifact path only after native validation
  succeeds, so anything at an artifact path has passed its check.
- **Spooled pieces.** Importer metadata and the plan are identical across spooled piece
  certificates, so one bounded process validates every occurrence sequence and statement, dropping
  each witness before reading the next.
- **Memory release.** A large split plan embeds all other piece stores. Once the K worker has checked
  its statement it drops the plan before building traces. The workflow likewise parses the export
  only to validate and hash it and releases the parsed tables before launching memory-limited
  workers.
- **Lock lifetime.** Paired job scopes are drained before the run lock is released, including when
  either job fails. Each scoped worker receives a duplicate of the lock file descriptor as stdin, so
  a resumed run cannot take the lock until an interrupted launcher's last worker has exited.
- **Direct child.** Scope mode execs the worker in the launcher's direct child, so the worker can set
  `PR_SET_PDEATHSIG` and confirm via `getppid` that its parent is still alive.
- **Export snapshot.** The workflow copies the export into the work directory and every worker reads
  that snapshot, so replacing the original file mid-run cannot make workers disagree.
- **Crash-safe binding.** Before installing a new configuration binding, both stage stamps are
  renamed away, so an interruption between steps cannot leave a stale stamp that validates new work.
- **Plan over manifest.** The durable plan is authoritative: if a run stopped after renaming the
  plan but before writing the manifest, the manifest is rewritten from the plan, and cache pruning
  after a failed publication keeps what the on-disk plan references.

## Consequences

Interrupted or killed runs can always be resumed from the work directory without trusting partial
outputs. The stdin trick ties resume safety to inherited descriptors; any change to how workers are
spawned must preserve it.

## Code
- `crates/vlean-plan/src/pipeline.rs` module, `paired_jobs`, `attach_worker`, `Scopes::launch`
- `crates/vlean-plan/src/pipeline.rs` `worker` piece-certificates and kernel stages
- `crates/vlean-plan/src/pipeline/certificates.rs` `discard_unpublished`
- `crates/vlean-plan/src/workflow.rs` `run`
