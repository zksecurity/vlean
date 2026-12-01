# The port's arena representation keeps the kernel's observable behaviour

Status: Accepted

## Context
The port stores expressions, levels and names in hash-consed arenas indexed by `u32` (`PORT.md`, Deviations). Several representation choices are needed to keep the kernel's observable results unchanged. They were explained only in scattered comments.

## Decision
- **Binder names, binder info and metadata are not represented.** The kernel's expression equality (`expr_eq_fn` without the binder-info comparison) ignores them, so leaving them out cannot change a verdict. The loader erases `mdata`, which the kernel's equality does compare, so a quotient type exported with `mdata` is not the kernel's type (covered by a test in `tests/fragment.rs`).
- **Local-context ids are never reused.** `Store::lctx` maps a free-variable id to its declaration. Ids only grow, so a free variable cannot alias another one within a checkpoint.
- **Export levels are hash-consed exactly as given, not simplified.** Universe spelling feeds addresses and info hashes, so the loader must not normalize.
- **Names are looked up structurally.** `«Quot.lift»` (one component) is not `Quot.lift` (two components). The kernel's hard-coded names (`Prims`) are resolved through the name tree, never by string spelling, so a single-component name cannot impersonate a primitive.
- **`LevelNode` constructor order matches Lean's `Level`** (zero, succ, max, imax, param). `normalize` compares kinds in this order through the derived `Ord`, so the variant order must not change.
- **`Levels::imax_case` takes `&mut self`.** Like `mk_imax`, it creates the level `1` when it reaches the kernel's `is_one` test.
- **A rejected inductive block leaves the environment and expression store as they were.** `add_inductive` rolls back on error.
- **Nested auxiliary names live in a namespace absent from the entire exported name table, later declarations included.** The expansion in `inductive/nested.rs` picks a root suffix beyond `env.names.len()`, so auxiliary names cannot collide with any real declaration.

## Consequences
Changing variant order, simplifying levels at load, or resolving names by spelling would silently change verdicts or addresses. These invariants have to be kept whenever the arenas are refactored.

## Code
- `crates/vlean-trace/src/expr.rs` module, `Store::lctx`
- `crates/vlean-trace/src/env.rs` `load_inner` (level records, name lookup for `Prims`)
- `crates/vlean-trace/src/level.rs` `LevelNode`, `Levels::imax_case`
- `crates/vlean-trace/src/inductive.rs` `add_inductive`
- `crates/vlean-trace/src/inductive/nested.rs` `compile_for_recording` (auxiliary namespace selection)
