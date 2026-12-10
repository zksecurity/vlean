# Nested public certificate: `occur` rules

Rule inventory of the `occur` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `occur.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-occur-neq-bvar` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-fvar-level` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-fvar-type` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-sort` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-const-slot` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-const-levels` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-app-f` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-app-a` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-lam-d` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-lam-b` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-pi-d` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-pi-b` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-let-t` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-let-v` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-let-b` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-nat` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-str` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-lit-kind` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-proj-slot` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-proj-idx` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-proj-e` | E: `x, y` | `NpNeq(x,y)` | — |
| `np-occur-neq-kind` | E: `x, y` | `NpNeq(x,y)` | — |
