# The join producer verifies child proofs before indexing them and caches child pins only from its own key

Status: Accepted

## Context

`JoinKey::proving_ctx` builds a join proof's trace from one or two child proofs supplied by the planner or by a file on disk. The stock OpenVM backend trace generator indexes into a child proof's public values, trace metadata and opening data using the shapes declared by the child verifying key. It assumes that the proof matches that key. A malformed or adversarial proof file can therefore cause out-of-bounds indexing or a trace that does not correspond to any valid child.

The join also needs, for each child layer (`flag`), the child key's commitment pair (`VkCommit`: pre-hash and cached DAG commitment). Computing the cached commitment is expensive, and `JoinKey::child_pin` is also used to build the trusted pins that the native verifier compares against (`generated_pins`).

## Decision

- `proving_ctx` first checks the public-value layout of every child (at least two vectors, with 66 and 16 limbs), requires all children to have the same layer flag, and verifies each child STARK under the locally held child VK. Only then does it hand the proofs to the backend trace generator.
- The per-layer `producer_child_pins` cache on a `JoinKey` is filled only inside `proving_ctx`, from the child VK held by this key, never from data in a child proof. `child_pin` returns the cached value when present and otherwise recomputes it from the same local VK. A cached pin is therefore always one the verifier would compute itself.

## Consequences

- A bad child proof fails fast with a `child STARK` error instead of a panic or a meaningless trace.
- Producing a join costs one extra native STARK verification per child.
- Because the cache is filled only from local key material, the trusted pins derived through `child_pin` do not depend on whether a producer context was ever built. Code that writes to `producer_child_pins` from any other source would break this.

## Code
- `crates/vlean-join/src/trace.rs` `JoinKey::proving_ctx`, `JoinKey::child_pin`
- `crates/vlean-join/src/lib.rs` `JoinKey` (`producer_child_pins`)
