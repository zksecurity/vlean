# The verifier's export reader is lazy, tolerates missing proofs, and checks member addresses independently

Status: Accepted

## Context

The consumer-side resolver computes addresses, info digests and axiom bounds from a kernel export
(DESIGN.md §10.10, "Hashing and comparison with a challenge"). Exports can be very large, can be
statement-only, and are untrusted input.

## Decision

- The term DAG stays in export text form; only nodes reached from a requested statement are parsed.
- A statement-only export may omit a theorem's value. Intake validates that record with the type in
  the value position, but the resolver keeps the witness absent, so the theorem's axioms are unknown
  rather than computed from a substitute.
- While dependencies are being discovered the term digest is provisional (an anonymous placeholder).
  It is recomputed once all dependencies have final addresses, before the result is cached.
- When collecting dependencies, the term digest is discarded; if one constant's address is missing,
  the result is marked incomplete and sibling constants are still checked.
- A block member address commits to the relative interface. It is checked independently when the
  ordinary info claims a name unknown to the export.

## Consequences

Memory stays proportional to what a query reaches. Missing proof data yields an incomplete axiom
bound, never a wrong one.

## Code
- `crates/vlean-verify/src/export.rs` `Table`, `Export::read`, `Resolver::address`, dependency collection, member interface check
