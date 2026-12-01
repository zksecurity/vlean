# Reference replay indexes claims first and validates every claim later

Status: Accepted

## Context

Several facts the reference checker needs are circular at face value. A recursor type mentions its own inductive slot, so hashing it needs the inductive's address before the block is complete. A later nested family can hash an earlier nested type. Constructors, member recursors and the block seal of an inductive admission share the seal's rank, so strict rank order alone does not decide which to replay first. The circuit has the same shape: its slot address column is a claim checked by the row that publishes the slot.

## Decision

Replay runs in phases, and anything indexed in an early phase is an unverified claim that a later phase must check.

1. A pre-pass reads the seal rows (`mark_completion`) and nested seeds (`nested-spec-root`, `nested-map-seal`, `nested-spec-member`). Every indexed completion must still pass ranked replay.
2. Member addresses are seeded before any rule digest is hashed: for an empty block from the closed sort and the inductive name; for a direct or family block for every member, constructor and recursor; for a nested block type `i` from the block array, recursor `i` from the public recursor array, and constructor `j` of type `i` from its segment. Ranked replay then checks each published slot's address against the root that the seal authenticates (`NestedRoot`) and against the publication row's checked position. A seeded member that is never published never reaches a constant fact or an export.
3. Unranked structural rows are validated. Field checks skip `Digests` fields because the block opening checks their length and canonicalises every digest.
4. Ranked rows are replayed in increasing rank. Within one rank the order is: ordinary rows, then direct recursor rules, then constructors and direct admissions, then family members, then the completed block. Ordinary premises are strictly lower-ranked; the phase order only lets same-rank seal rows find the constructor and recursor facts they read.

## Consequences

The checker handles self-referential blocks without a fixpoint, at the cost of an invariant every new seed must respect: a seeded value may be read only by rows whose own replay later checks it, and replay must reject a certificate whose seeds are not all confirmed.

## Code
- `crates/vlean-refcheck/src/lib.rs` `check_with_rank_bits`
- `crates/vlean-refcheck/src/lib.rs` `validate_fields`
- `crates/vlean-refcheck/src/ranked.rs` `Facts::mark_completion`
- `crates/vlean-refcheck/src/digest.rs` `Digests::empty_block`
- `crates/vlean-refcheck/src/digest.rs` `Digests::family_block`
- `crates/vlean-refcheck/src/ranked/nested/publish.rs` `seed`
- `crates/vlean-refcheck/src/ranked/nested/publish.rs` `Seeds`
