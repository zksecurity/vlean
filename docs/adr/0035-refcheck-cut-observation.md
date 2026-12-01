# Cut observation is a passive side channel of ordinary replay

Status: Accepted

## Context

The planner cuts an oversized admission into judgment pieces (DESIGN.md §10.18). To choose cut points it needs the exact provider graph that the reference checker actually used: which ranked and structural premises each row looked up, including the conditional shortcuts (optional premises skipped because two ids are equal). Recomputing this graph separately would risk diverging from what replay really consumed.

## Decision

The reference checker exposes an optional observer, installed in thread-local state for the duration of one `check` call. Replay reports every successful premise lookup and every conclusion to it. The observer only records; it never feeds back into a premise check, so replay accepts or rejects exactly the same certificates with or without it. The observer serves the untrusted cutter only.

- `replay` accepts only an ordinary single plain admission (no boundary, one export, one `adm-*` row of a non-inductive kind). Family seals and local declaration interfaces are outside the cut domain: an inductive block always stays whole.
- `observe_piece` observes any piece, recording which premise positions consume rank-zero (imported) judgments, so the glue step can redirect them.
- A row's exportable judgment opening is recorded for every conclusion except a mode-0 `DefEq`. A `DefEq` crossing a boundary must be valid in eager mode (`docs/rules.md` §7.4), so only a strict (mode-1) fact can be exported. Uses of a rank-zero `DefEq` still record their opening, because an imported equality serves both modes.
- A drop guard clears the thread-local observer when `observe_piece` returns, including when a caller catches an unwinding panic from replay, so a later `check` on the same thread never reports into stale state.

## Consequences

Observation cannot weaken soundness, since it has no effect on acceptance. The cutter sees exactly the lookups that succeeded, so its cones match replay. Inductive admissions and non-plain certificates cannot be cut.

## Code
- `crates/vlean-refcheck/src/dependencies.rs` `replay`
- `crates/vlean-refcheck/src/dependencies.rs` `observe_piece`
- `crates/vlean-refcheck/src/dependencies.rs` `conclusion`
- `crates/vlean-refcheck/src/dependencies.rs` `ranked`
