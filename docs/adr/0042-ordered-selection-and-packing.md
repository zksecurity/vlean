# Selection replays in export order and withholds units until their admission succeeds

Status: Accepted

## Context

The planner packs units into budgeted batches using worker measurements and speculative probes, but
the plan must only contain units whose admission was actually replayed against exactly the
environment the batch will see (DESIGN.md §7.8, §10.10).

## Decision

- Selection runs on the original export prefix: a unit's dependencies are earlier Lean
  declarations, and single-unit replay exposes the additional kernel imports.
- Emission installs the external interfaces once and withholds every selected unit, including those
  earlier in export order, until its admission succeeds.
- Coverage indices count every declaration record except unsafe and partial definitions, exactly as
  the scan loader does; estimates need no term arena or certificate boundary.
- Unit indices follow export order, so a newly ready unit can have an in-batch dependency even when
  the last provider to become available lies elsewhere.
- When a packed probe fails with a declaration refusal, packing tries one shorter prefix before
  giving up the available space. An unchecked half still passes through the final ordered replay.
- Worker-measured boundaries of a packing chunk are checked in replay order before ordinary replay
  may bisect locally recorded groups. A successful group publishes all its unit cores, including
  after local bisection.

## Consequences

Speculative measurements affect only efficiency; ordered replay is the sole gate for membership.

## Code
- `crates/vlean-plan/src/select.rs` `Source::emit_on_stack`, `estimate_units`, `GroupProbe`, `pack`, `select_forked` (unit selection loop)
- `crates/vlean-plan/src/select/packing_chunks.rs` `verify_worker_imports`
