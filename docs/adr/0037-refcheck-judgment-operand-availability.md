# Judgment operands are authenticated per occurrence and per rank

Status: Accepted

## Context

A judgment that crosses a batch boundary (a judgment import or export) names its operands by digest. Those digests mention declaration addresses, including addresses reached only through the carried types of free variables. The digest cache of the reference checker memoises node digests across the whole certificate, regardless of rank.

## Decision

`Digests::judgment_operand` walks the entire opening of each operand occurrence, including the types below free variables, and requires every declaration address it reaches to be available at the occurrence's rank: an imported slot with a bound import, or a slot admitted at a strictly lower rank with its admission fact present. Private slots are never available. A digest already in the cache is not taken as evidence of availability, because it may have been computed for a use at a higher rank or for an unrelated row.

## Consequences

Each boundary occurrence pays a full traversal of its opening, but a judgment can never be exported or imported over a declaration that is not yet public at that rank. Operands with loose bound variables are rejected.

## Code
- `crates/vlean-refcheck/src/digest.rs` `Digests::judgment_operand`
