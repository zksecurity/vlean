# Nested public certificate: `classes` rules

Rule inventory of the `classes` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `classes.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-classes-findn-miss-end` | EA: `xs`; N: `j, v` | `NpFindN(xs,v,j)=j` | — |
| `np-classes-findn-hit` | E: `x`; EA: `xs`; N: `j, v` | `NpFindN(xs,v,j)=j` | — |
| `np-classes-findn-step` | E: `x`; EA: `xs`; N: `idx, j, v` | `NpFindN(xs,v,j)=idx` | — |
