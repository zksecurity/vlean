# Hash witness roots cover every digest an AIR may request

Status: Accepted

## Context
The hash witness computes digests of store nodes by recursion from a set of roots, and the per-node digest providers then serve `ExprHash`, `LevelHash` and `LevelsHash` lookups. The AIRs check every Poseidon2 computation independently (DESIGN.md section 5.4), so the witness only has to be complete: every digest an AIR looks up must have a provider row.

## Decision
- The `digest`, `ldigest` and `ladigest` claim AIRs copy a requested digest from the per-node providers. They also serve certificate digest rows that no other rule consumes ("unused wire claims"), so such rows remain satisfiable instead of making the trace unprovable.
- A nested member's address is a claim of its publication row, checked by the AIR against the root that the seal authenticates (`docs/rules.md` section 9.3). The witness seeds these addresses (`Hashes::seed_nested`) before hashing any digest that may mention the member, since the member's constant hashes with that address.
- Nested template comparisons (`nested-expand-reuse`, `nested-expand-new`) look up the digests of their `abstracted` and `matched` terms, and `red-iota*` and `template-absent-step` look up digests of `rhs` and `tail`. These terms need not be subterms of any other hashed expression, so they are added as explicit roots.

## Consequences
A new rule that looks up a digest of a term not reachable from existing roots must add that term as a root, or witness generation leaves the lookup unprovided. Ordering matters: nested member addresses before any digest that depends on them.

## Code
- `crates/vlean-circuit/src/hash_air.rs` `digest_claim`
- `crates/vlean-circuit/src/hash_witness.rs` `Hashes::build`, `Hashes::seed_nested`
