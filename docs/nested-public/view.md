# Nested public certificate: `view` rules

Rule inventory of the `view` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `view.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-view-ctorlist-nil` | C: `c`; EA: `cs` | `NpCtorList(c,0,cs)` | — |
| `np-view-ctorlist-step` | C: `c, k`; E: `x`; EA: `cs, p`; LA: `lnil`; N: `j` | `NpCtorList(c,j+1,cs)` | — |
| `np-view-blocktype` | C: `c`; D: `interfaces, root`; N: `count, i, params, u` | `BlockType(root,u,params,count,i,c)` | — |
| `np-view-all-nil` | D: `root`; EA: `all`; N: `count, first` | `NpAll(root,count,first,0,all)` | — |
| `np-view-all-step` | C: `c`; D: `root`; E: `x`; EA: `all, p`; LA: `lnil`; N: `count, first, j, np, u` | `NpAll(root,count,first,j+1,all)` | — |
