# Structural premises are well-founded by a designated decreasing input

Status: Accepted

## Context

Structural facts are pre-indexed from the certificate's unranked rows and then looked up as premises. A lookup proves a fact appears, not that it was derived first, so a cycle of rows could justify itself. DESIGN.md §8.3 says a structural fact has premises only about the children of its node; that is not literally true for every relation. In `Close` the binder array shrinks while the body grows.

## Decision

Every recursive structural premise decreases one designated input id of its relation, not necessarily every input. For `Close` that input is the binder array. Premises across relations flow only one way: from expression substitutions to level and array substitutions, and from substitutions to lookup, then occurrence, then membership. Within one relation the designated id decreases; across relations the flow is acyclic. Together these give a well-founded order, so the pre-indexed rows cannot justify a cycle. Level order and normal-form facts (`LLt`, `LDom`, `LNList`, `LNorm`) use their own order, argued in `crates/vlean-circuit/src/rule/order.rs` and `docs/rules.md` §5.

## Consequences

A new structural relation or premise must name its decreasing input and fit the cross-relation flow. A premise that points back up the flow, or that does not decrease the designated input, would open a cycle.

## Code
- `crates/vlean-refcheck/src/structural.rs` `Structural::premise`
- `crates/vlean-refcheck/src/structural/order.rs`
