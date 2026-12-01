# Lenient fixtures are written in a small Lean-like term syntax

Status: Accepted

## Context
The adversarial inductive tests (DESIGN.md section 11.10) need export files that contain declarations the kernel rejects. Writing lean4export NDJSON records by hand is error-prone, and Lean cannot produce such declarations.

## Decision
`lenient::export` parses a small term syntax into export records, which it appends to an honest fixture. Recursors are the ones the port generates with the given checks skipped, optionally edited afterwards. A block the port rejects before it reads recursors can instead take placeholder recursors: a `Prop`-typed recursor without rules for each type.

The syntax:
- Binders: `(x : A) → B` (also `{x : A}`, several names per binder as in `(x y : A)`, and `->`), plus the non-dependent `A → B`.
- Lambdas: `fun (x : A) => b`.
- Application by juxtaposition.
- Sorts: `Sort l`, `Type`, `Type l`, `Prop`.
- Constants with an explicit universe instance: `List.{u}`.
- Levels: a number, a universe parameter, `l+n`, `max l l`, `imax l l`, or a parenthesized level.

## Consequences
Cases stay readable on one line, in the form `Case::declaration`. The parser is test-only and is not hardened against arbitrary input.

## Code
- `crates/vlean-trace/src/lenient/export.rs` `parse`, `Export::expr`, `Export::block`, `Export::draft`, `Block`, `Member`
