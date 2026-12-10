# Nested public certificate: `tele` rules

Rule inventory of the `tele` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `tele.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-tele-take-zero` | EA: `p, xs` | `NpTake(xs,0)=p` | — |
| `np-tele-take-nil` | EA: `p, xs`; N: `n` | `NpTake(xs,n+1)=p` | — |
| `np-tele-take-cons` | E: `a`; EA: `nil, p, q, single, tail, xs`; N: `n` | `NpTake(xs,n+1)=p` | — |
| `np-tele-dropl-zero` | EA: `xs` | `NpDropL(xs,0)=xs` | — |
| `np-tele-dropl-nil` | EA: `xs, ys`; N: `n` | `NpDropL(xs,n+1)=ys` | — |
| `np-tele-dropl-cons` | E: `a`; EA: `nil, single, tail, xs, ys`; N: `n` | `NpDropL(xs,n+1)=ys` | — |
