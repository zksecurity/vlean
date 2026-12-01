# Positional level renaming and is_geq are cold-path selector groups

Status: Accepted

## Context
DESIGN.md section 8.13 keeps the hot base calculus one AIR per rule and lists "`linst*`" and "the level rules" among the hot rules. Two level relations are nevertheless used only by inductive admission: positional renaming of universe parameters into a recursor's scope (`LInstL`, `docs/rules.md` sections 3.2 and 3.3) and the kernel's `is_geq` (`LvlLeq(u, 0, v, 0)`, `docs/rules.md` section 5).

## Decision
The `linstl-*` rules form `group-level-shift` and the `geq-*` rules form `group-level-geq`. Only inductive admission positionally renames parameters into a recursor's scope, and only inductive admission compares universes with `is_geq` (the universe-of-fields check), so these rules are cold-path. Grouping them saves AIRs under the 256-child-AIR limit, and the groups are activated only in batches that admit an inductive.

## Consequences
DESIGN.md section 8.13's list of hot rules should be read as excluding `linstl-*` and the `is_geq` rules. If a hot rule ever starts consuming `LInstL` or `LvlLeq`, these groups would activate in ordinary batches and should be reconsidered.

## Code
- `crates/vlean-circuit/src/groups.rs` `GROUPS` (`group-level-shift`, `group-level-geq`)
