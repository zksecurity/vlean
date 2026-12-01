# Speculative selection work is reserved, discarded and reclaimed against measured memory

Status: Accepted

## Context

Selection workers record singletons and cut oversized units ahead of the ordered coordinator
(DESIGN.md §10.10). Their results may never be used, they hold memory reservations, and the
coordinator may need that memory for its own cut or recording.

## Decision

- A reply state that holds parsed pieces is already counted in measured memory headroom, so it is
  not reserved again.
- When a cut's measured boundary imports a core not yet available, the coordinator discards the
  reply and returns the missing imports, but leaves the worker running under its reservation: a late
  fault, partial reply or slow split has no bearing on this unit.
- A completion event for a worker the coordinator already reclaimed is ignored.
- Rewinding a worker's native prefix to an earlier unit may copy the export's pages, so the job's
  reservation adds the export's private memory.
- A request that never reached a worker terminates that worker; the coordinator can do the job inline
  if ordered selection asks for it.
- Kept results hold no running reservation. To free memory for the coordinator, payloads are dropped
  starting with the furthest unit, rechecking actual available memory after each.
- Finishing the pool takes both singleton and cut counters together, because `Drop` calls `stop`
  again and must see reset counters.

## Consequences

Speculation never blocks ordered progress and never double-counts memory, at the cost of discarding
completed work under pressure.

## Code
- `crates/vlean-plan/src/select/singleton_workers.rs` `ReplyState`, `cut`, `completed`, `fill`, `reserve_for_coordinator`, `stop`
