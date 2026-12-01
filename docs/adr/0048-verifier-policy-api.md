# The verifier policy API lets the consumer choose root, theorem, trust and names

Status: Accepted

## Context

The native verifier library (DESIGN.md §7.8, §10.10) is used by consumers who must not rely on any
publisher-chosen naming or structure.

## Decision

- Hierarchical names in the API are lists of components ordered from the anonymous root outwards;
  numeric components are decimal strings so arbitrarily large Lean numerals stay exact.
- `UserPolicy` is chosen by the consumer: the publication root, the theorem and the axiom allowlist.
  Names resolve in the consumer's own export, never in data supplied with the proof.
- `UserPolicy::before` is a complete postorder assumption tree; empty selects E, or the consumer
  supplies a closed prior proof.
- `Opening` is untrusted. Its redundant fields exist only to give specific errors before the path is
  folded; the fold is what authenticates it.

## Consequences

A verification result depends only on the consumer's export, policy and local keys.

## Code
- `crates/vlean-verify/src/lib.rs` `Component`, `UserPolicy`, `Opening`
