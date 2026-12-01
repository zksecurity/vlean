# Judgment cuts are searched with cheap, conservative heuristics and accepted only on exact cost

Status: Accepted

## Context

Cutting an oversized ordinary admission into judgment pieces (DESIGN.md §10.18) requires choosing
boundary providers in a provider graph that can hold tens of thousands of judgment rows. Each exact
evaluation of a candidate materializes its cone, replays it natively and builds the full K trace to
count padded cells, and can rebuild the whole consuming derivation. Evaluating every candidate is
too slow; picking candidates on estimates alone is unsafe for budgets. The glue check that proves
the pieces compose must also avoid identifying nodes that are merely equal by accident.

## Decision

- **Candidate order for greedy cuts.** The search first tries a shortlist, then runners-up, then a
  strided sample (about 32 candidates spread across the surviving topological order), and finally all
  remaining candidates if the sample yields no feasible producer. Exact padded cells, which charge any
  duplicated work, decide every accepted candidate.
- **Shortlist for large trees.** When there are more than 4096 candidates and the source exceeds the
  row budget, large trees typically contain thousands of tiny equality providers between successive
  substantial cuts, and adjacent providers have nearly equal cones. The search therefore ranks, at
  each of four scales of the target size (4/4, 3/4, 2/4, 1/4), the candidates whose estimated cone
  fits, by exclusive then inclusive size, and measures only the best and the runner-up of each scale
  first.
- **Partition ordering.** Partitioning a saved recording walks the provider graph in DFS postorder,
  which keeps adjacent subderivations together. A saturating (capped) sum of child weights identifies
  cheap cones that are copied into consumers rather than given their own boundary (threshold 512).
  Overcounting shared rows here can only introduce an extra boundary; it cannot change a checked
  premise.
- **Preferred versus hard budget.** Partitioning may aim for a preferred memory target below the hard
  budget, and subdivides a group that misses the target when it has more than one root, because a
  smaller target can expose a cheaper complete plan even if one indivisible group misses it. Every
  leaf must still meet the original hard budget before it is accepted.
- **No LvlLeq boundaries in practice.** `LvlLeq` judgments are consumed only inside inductive
  admissions, and inductive blocks are never cut, so the boundary tests exercise only Check, Infer,
  Red and DefEq providers.
- **Glue identification.** The single-store replay oracle takes only serialized piece contents and
  identifies nodes only where a shared declaration interface or a judgment junction forces equality.
  Unrelated binder witnesses keep separate store ids, so glue never manufactures equalities the
  pieces did not prove.

## Consequences

Search time is bounded on large sources, but the greedy result is not optimal and its failure does
not establish a lower bound on machine size. Heuristic constants (32, 4096, the four scales, 512)
affect only which candidates are measured, never soundness or the budget check.

## Code
- `crates/vlean-plan/src/cut.rs` `Derivation` candidate search (shortlist, runners-up, sampled)
- `crates/vlean-plan/src/cut.rs` `tests` boundary judgment kinds
- `crates/vlean-plan/src/cut/partition.rs` `order`
- `crates/vlean-plan/src/cut/partition.rs` `partition`
- `crates/vlean-plan/src/cut/glue.rs` module
