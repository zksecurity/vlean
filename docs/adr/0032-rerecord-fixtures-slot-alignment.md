# Re-recorded fixtures name unaligned slots from a fresh recording

Status: Accepted

## Context
`examples/rerecord_fixtures.rs` re-hashes saved certificates against a fresh export while keeping their recorded derivations (see issue #51 for the alignment weakness).

## Decision
Slots reachable from aligned slots are named by structural alignment. A slot that no named slot mentions is matched by kind and stored-type digest against the imports of a fresh recording of the same declarations. Missing import entries come from the fresh recording, or else from recordings of their smallest users. The smallest user of every missing import is tried first, in a single recording. Axiom sets are copied position by position from the fresh recording, which relies on this invariant: two recordings of the same declarations open the same axiom sets in the same order. The tool refuses a certificate whose set count differs.

## Consequences
If the recorder ever opens axiom sets in a data-dependent order, the copy has to match sets by digest instead.

## Code
- `crates/vlean-trace/examples/rerecord_fixtures.rs` `Export::names`, `Export::imports`, axiom-set copy
