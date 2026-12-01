# The expression store's private flag propagates through every child

Status: Accepted

## Context
Private slots (members of the private family of a nested admission, `docs/rules.md` section 9.3) have no kernel environment entry and must never leak into a public fact or export (`public(c)` in `docs/rules.md` section 7.2). Rules test this through the `private` flag of an expression store row (`ExprPrivate`) and of a slot (`SlotPrivate`).

## Decision
The expression store constrains each row's `private` flag to equal the OR over every reference the node holds: the slot of a constant; the owner slot and the target of a projection; the carried type of a free variable; and every child of an application, lambda, pi or let. The carried type of a free variable and the owner slot of a projection are included deliberately, although they are not "subterms" in the usual sense, because a private reference there would otherwise be invisible to a single flag lookup.

## Consequences
A single `ExprPrivate(e) = 0` lookup certifies that no private slot is reachable anywhere below `e`, including through types of free variables and projection owners. Adding an expression kind or a new reference field requires extending this OR.

## Code
- `crates/vlean-circuit/src/store.rs` `expression_air` (private flag computation)
