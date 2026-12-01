# Equality emission mirrors the kernel's comparison order step by step

Status: Accepted

## Context
DESIGN.md section 11.3 and decisions 102/103 say that emission follows the kernel's order of comparison, with a few listed exceptions. The kernel's evaluation guards depend on the search path (DESIGN.md section 5.5), so the order in which the recorder tries each derivation decides which guards a certificate must satisfy. The concrete kernel steps that fix the order were recorded only in comments.

## Decision
The recorder's `DefEq` search (`Recording::defeq_core` and helpers) and its reductions follow these kernel facts:
- The kernel's quick binding and sort cases come before lazy delta. With `ForgeLevelLeq`, two inequivalent sort levels get the left side's normal form, as a malicious prover would write it.
- Catalogue typing keeps literal universe trees, while the port's corresponding constants may already be identical after universe simplification. Constants are aligned by level congruence before delta, and the port's syntactic quick check is restored for expressions that differ only in unsimplified universe trees. A recorded reduct may spell levels differently from the port's (`reduce_operand` returns it together with its derivation).
- Cheap beta/zeta normalization of both sides comes before proof irrelevance and height-directed delta unfolding. A proof is decided by proof irrelevance before lazy delta.
- `is_def_eq_offset` compares predecessors before arithmetic. The recorder never re-compresses a literal it has just exposed as `succ`.
- In one-sided delta cases Lean first tries `try_unfold_proj_app` on the opposite side, and its result may already have the desired head.
- Lazy delta unfolds a primitive without evaluating it in an open comparison outside eager mode, and always when the primitive is applied to fewer than two arguments (`defeq-delta-nat`).
- When both projections are still stuck, even with a WHNF subject, the remaining projection rule compares their subjects directly. `TypeChecker::lazy_projection_subjects_equal` asks only whether lazy delta already settles the subjects. The recorder then selects fields with its checked projection rules, because comparing whole subjects again could enter unrelated fields of a partly exposed constructor.
- A final refusal inspects the two stuck subjects at that point. Speculative conversions elsewhere in the declaration cannot explain the error.
- The lazy equal-head optimization checks universe arguments first, then term arguments from the outside of the spine inward (`equal_head_arguments`). `TypeChecker::regular_args_equal` is the port's same-regular-head decision, and the recorder consults it before building argument witnesses. Application congruence compares heads once, then arguments in order, with each binary `defeq-app` row reusing the preceding prefix as its first premise.
- `whnf` does cheap reduction on the whole application before taking one head-delta step. Normalizing the partial function first could expose bodies that the kernel never unfolds. `whnf_core` tries iota with the entire argument spine, and the rule carries every argument after the major premise.
- The `Reduction` modes encode the projection strategy: the search first avoids delta on projection subjects, then allows it on subjects only. Full WHNF may also unfold the resulting head.
- Literal level zero is enough for the kernel's normalized `is_prop` test, so the structure-eta and proof-irrelevance guards compare the sort level with `ZERO` directly instead of normalizing it.
- `result_agrees` identifies universe occurrences that have equal kernel normal forms, then lets the port compare the expressions. This check is not part of the witness, even on success.

## Consequences
Changing the order of attempts in the recorder can change which guard rows a certificate needs, and can make the recorder refuse declarations the kernel accepts. Order changes need a comparison-order review (`docs/reports/reviews/g7-dispositions.md`).

## Code
- `crates/vlean-trace/src/emission/equality.rs` `result_agrees`, the `DefEq` search, `equal_head_arguments`, `application_congruence`
- `crates/vlean-trace/src/emission/guard.rs` structure eta and proof-irrelevance `is_prop` tests
- `crates/vlean-trace/src/emission/typing.rs` `whnf` reconstruction
- `crates/vlean-trace/src/emission/natural.rs` `reduce_operand`
- `crates/vlean-trace/src/emission/mod.rs` `Reduction`
- `crates/vlean-trace/src/tc.rs` `regular_args_equal`, `lazy_projection_subjects_equal`
