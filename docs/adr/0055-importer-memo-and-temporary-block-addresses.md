# The importer memoises digests and axiom sets per context and rolls back a refused inductive block completely

Status: Accepted

## Context

The importer (`vlean-import`) computes an address, an info digest and an axiom set for every declaration in a lean4export stream, which can hold millions of expression nodes. It memoises per expression id to keep this linear. Three facts limit what can be memoised.

- Universe parameters are named in the export but positional in vlean's encoding. The digest of an expression that mentions a universe parameter therefore depends on the parameter list of the declaration it occurs in.
- An inductive block's members have addresses that depend on the block's own content. While the block is being hashed, its terms name members that have no address yet. Its content is hashed in block-relative mode (inductive types as `EXPR_SELF`) and its interface commitment is hashed with `MEMBER_REFERENCE` placeholders (docs/hashing.md §4 and §5.2).
- A block's axiom set excludes the block's own constants (DESIGN.md §6.4).

## Decision

- Normal-mode digests are memoised in `plain_digest` for expressions without universe parameters and in `ctx_digest`, keyed by `(expression, parameter-list context)`, for the rest. Block-relative and interface digests are memoised only in a per-call map (`rel_memo`), because their meaning depends on the block in scope.
- In `expr_axioms`, a node that mentions a constant of the block being admitted is memoised only in a local map for that call. Its value omits the block's own constants, so caching it globally would understate the axiom set when the same node is reached from another declaration.
- `Import::block` first computes the structure and interface commitments with symbolic member references. It then pushes the members into `decls` and `by_name` with their final addresses and placeholder infos, and only after that computes the normal-mode infos, which may reference the members by address.
- If computing those infos fails because some dependency has no address, the importer removes the members from `decls` and `by_name` and pops the block's stats. It also clears `plain_digest` and `ctx_digest` and resets every `expr_axioms` entry. Digests computed while the temporary addresses were visible must not resolve a later reference to the refused block.

## Consequences

- Import is linear in the export size in the common case. A refused block costs one full cache flush, which is acceptable because unaddressable blocks are rare in genuine exports.
- Any new cache that can observe a member address must also be cleared on the rollback path, or a refused block's addresses can leak into later digests.
- Memoisation correctness depends on the context key: adding a new mode that changes a digest requires either a new key component or a per-call memo.

## Code
- `crates/vlean-import/src/lib.rs` `Import::expr_digest`, `Import::cached`, `Import::context`
- `crates/vlean-import/src/lib.rs` `Import::expr_axioms`
- `crates/vlean-import/src/lib.rs` `Import::block`
