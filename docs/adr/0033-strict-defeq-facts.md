# `DefEq` facts carry a strictness flag for the kernel's eager-reduction mode

Status: Accepted

## Context
The kernel compares terms in two modes: an ordinary mode, and the eager-reduction mode that `infer_app` enters for an `eagerReduce _ _` argument. Some comparisons hold only outside eager mode, because outside it a free variable exempts `reduce_nat` from evaluating (`docs/rules.md` section 7.4). Rules whose own facts carry no mode cannot cite a fact that is valid only outside eager mode. These rules are `Red` facts (iota premises), `red-iota-k`, `red-quot-*` and `EtaFields`.

## Decision
- `Recording::defeq_mode` returns the rank together with whether the fact holds in eager mode. In eager mode only strict facts are found or derived.
- `strict_defeq` forces eager mode and serves every consumer whose fact has no mode: `red-iota-k`, `red-quot-*`, `eta-fields` / `EtaFields`, and the element comparisons in iota.
- `push_defeq` marks a row strict unless it uses a free-variable exemption, or one of its `DefEq` premises (`(index, left, right)`) is not strict.
- A strict row's fact holds in both modes. Its bus projection keeps the row's own mode, and a test checker treats a strict `DefEq` row as also providing the non-strict fact.
- Provider reuse (`prior_equality`) prefers a strict earlier provider, and a `strict` request accepts nothing else.

## Consequences
Every new consumer of `DefEq` must decide whether it needs a strict fact. Citing a non-strict fact from a modeless rule is rejected by the checkers.

## Code
- `crates/vlean-trace/src/emission/equality.rs` `defeq_mode`, `strict_defeq`, `strict_fact`, `push_defeq`
- `crates/vlean-trace/src/emission/iota.rs` element comparisons
- `crates/vlean-trace/src/emission/structure.rs` eta fields
- `crates/vlean-trace/src/emission/projection_key.rs` `DefEq` projections
- `crates/vlean-trace/src/emission/providers.rs` `prior_equality`
- `crates/vlean-trace/tests/emission.rs` premise interpreter
