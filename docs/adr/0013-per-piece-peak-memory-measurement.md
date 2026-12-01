# Judgment boundary pieces measure peak memory by resetting VmHWM between proofs

Status: Accepted

## Context

The judgment boundary test reports the peak resident memory of proving each piece (producer,
consumer, mixed, open) in one process. The allocator retains pages across proofs, so the process
high-water mark after the first proof would hide the cost of the later ones.

## Decision

Before each piece, the test writes `5` to `/proc/self/clear_refs`, which on Linux resets the
process's `VmHWM`. This permits a per-piece observation within one process. Where the write fails
(non-Linux), the test prints no `VmHWM` line for that piece.

## Consequences

The measurement is Linux-specific and per process, not per allocation.

## Code
- `crates/vlean-circuit/src/tests/judgment_boundary.rs` per-piece measurement loop
