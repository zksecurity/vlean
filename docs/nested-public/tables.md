# Nested public certificate: `tables` rules

Rule inventory of the `tables` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `tables.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-tables-tables-nil` | EA: `block`; L: `h_sort`; N: `first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive` | `NpTables(block,first,k,nTbls)` | — |
| `np-tables-tables-struct` | E: `c_ty, c_ty_r, m_ty, m_ty_r, r`; EA: `block, pre, ps, vs`; L: `h_sort`; C: `c_slot, m_slot`; N: `c_nf, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, i, m_n_ctors, m_n_idx, t` | `NpTables(block,first,t,i)` | — |
| `np-tables-tables-skip-index` | E: `m_ty, m_ty_r`; EA: `block`; C: `m_slot`; N: `first, i, m_n_ctors, m_n_idx, t` | `NpTables(block,first,t,i)` | — |
| `np-tables-tables-skip-ctors` | E: `m_ty, m_ty_r`; EA: `block`; C: `m_slot`; N: `first, i, m_n_ctors, m_n_idx, t` | `NpTables(block,first,t,i)` | — |
| `np-tables-pb-step` | E: `b0, bd, body, fdom, p, rest`; EA: `block, nil, one, vs, vs2`; C: `struct_c`; N: `first, i, k, tb` | `NpProjBodies(block,first,struct_c,vs,k,i,rest,tb)` | — |
| `np-tables-pb-nil` | E: `rest`; EA: `block, vs`; C: `ctor, struct_c`; N: `first, i, member, tb` | `NpProjBodies(block,first,struct_c,vs,0,i,rest,tb)` | — |
| `np-tables-proj` | E: `m_ty, m_ty_r, vty`; EA: `block`; C: `ctor, m_slot`; N: `arity, first, m_n_ctors, m_n_idx, member, nf, tb, vl` | `NpProj(block,first,tb)` | — |
| `np-tables-projbody-nil` | EA: `block`; N: `first, tb` | `NpProjBody(block,first,tb,0)` | — |
| `np-tables-projbody-step` | E: `body`; EA: `block`; L: `h_sort`; N: `first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, i, tb` | `NpProjBody(block,first,tb,i+1)` | — |
| `np-tables-res-sort` | E: `e`; EA: `block`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-bvar` | E: `e`; EA: `block`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-const` | E: `e, vty`; EA: `block`; N: `arity, first, lvl, vl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-app` | E: `a, b, e`; EA: `block`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-pi` | E: `a, b, e`; EA: `block`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-lam` | E: `a, b, e`; EA: `block`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-let` | E: `b, e, t, v`; EA: `block`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-proj` | E: `e, vty, x`; EA: `block`; N: `arity, first, lvl, vl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-nat` | E: `e`; EA: `block`; C: `slot`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-res-str` | E: `e`; EA: `block`; C: `slot`; N: `first, lvl` | `NpRes(block,first,lvl,e)` | — |
| `np-tables-projall-nil` | EA: `block`; N: `first` | `NpProjAll(block,first,0)` | — |
| `np-tables-projall-step` | EA: `block`; N: `first, tb` | `NpProjAll(block,first,tb+1)` | — |
| `np-tables-done` | EA: `block`; L: `h_sort`; N: `first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive` | `NpTablesDone(block,first)` | — |
