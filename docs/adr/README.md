# Architecture decision records

Code in `crates/` carries no comments (`scripts/check-comments.py` enforces this with a ratchet). A non-obvious decision is recorded here instead, one decision per file, numbered in the order it was recorded:

```
# <decision as a short statement>

Status: Accepted | Superseded by NNNN

## Context
## Decision
## Consequences
## Code
- `path` `symbol`
```

`DESIGN.md` and `docs/rules.md` remain the specification; an ADR records a decision those documents do not state.
