# Generated recursor checks reproduce Lean's rejection of inequivalent instantiated universes

Status: Accepted

## Context

Lean 4.36.0's `check_recursors` (`kernel/inductive.cpp`) type-checks each generated recursor
type after the block is declared. When the recursor type applies a member it instantiates,
`instantiate_lparams` rebuilds every `max`/`imax` node through `mk_max`/`mk_imax`, so a universe
written `imax u 1` in the declaration becomes `max u 1` in the instantiated member, while a local
of the recursor type keeps the type copied verbatim from the declaration. `normalize (imax u 1)`
is `max u 1` but `normalize (max u 1)` is `max 1 u`, so the two are not `is_equivalent`, and Lean
reports `application type mismatch` at that application even though the constructor types alone
are accepted. Spelling the same universe `max u 1` makes the block acceptable. This is a
kernel-observable verdict that K must reproduce exactly, not a semantic universe question.

## Decision

K reproduces the kernel's verdict on every pinned shape and spelling, using the generated
recursor checks of `docs/rules.md` section 9.2:

- The pinned variants are blocks over `axiom B.{w} : Sort w` and `axiom b.{w} : B.{w}` (the
  direct block uses the axiom-free `PEmpty.{w} : Sort w`, since direct blocks have empty axiom
  sets), in constructor-free, direct, family (mutual) and nested forms. Further shapes are pinned by
  `tests/lean/RecursorShapesKernel.lean`. Every kernel verdict was obtained with `addDeclCore` on
  fresh universe objects.
- For a rejected spelling, the recursor type checks only with a `DefEq` between `B.{imax u 1}` and
  `B.{max u 1}` that no rule derives. With the generated recursor checks skipped, the lenient
  tracer writes the derivation and cites rank 1 for each underivable `DefEq`. Every forged citation
  must be the argument comparison of a `check-app` whose function is the instantiated member and
  whose argument is a recursor-type local (or a motive's copied domain against an instantiated
  index); no AIR constraint fails, the `DefEq` bus is the only unbalanced bus, and the reference
  checker names the same premise. A nested block fails both the auxiliary block's check (on the
  private constructor copy) and the restored check.
- Accepted spellings are admitted and export exactly the cores the importer computes.

## Consequences

K's admission of inductive blocks agrees with Lean's on universe spelling, including cases where
Lean's verdict is not invariant under semantically equal universes. New kernel versions must be
re-pinned against these shapes.

## Code
- `crates/vlean-circuit/src/tests/level_regressions.rs` `Variant`, `VARIANTS`, `KERNEL_SHAPES`, `generated_recursor_type_rejects_inequivalent_instantiated_universes`, `additional_recursor_shapes_match_kernel_universe_verdicts`
