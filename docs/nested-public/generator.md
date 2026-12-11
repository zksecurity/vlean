# Nested public certificate: `generator` rules

Rule inventory of the `generator` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `generator.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-generator-scan-nil` | EA: `block`; C: `ctor`; N: `c, first` | `NpMinorScan(block,first,c,ctor,0,0,0)` | — |
| `np-generator-scan-hit` | EA: `block, ds`; LA: `lvls`; C: `ctor, ind`; N: `at, c, first, hits, n_ihs, s` | `NpMinorScan(block,first,c,ctor,s+1,hits+1,s)` | — |
| `np-generator-scan-miss-cls` | EA: `block, ds`; LA: `lvls`; C: `ctor, ind, sctor`; N: `at, c, cls, first, hits, n_ihs, s` | `NpMinorScan(block,first,c,ctor,s+1,hits,at)` | — |
| `np-generator-scan-miss-ctor` | EA: `block, ds`; LA: `lvls`; C: `ctor, ind, sctor`; N: `at, c, first, hits, n_ihs, s` | `NpMinorScan(block,first,c,ctor,s+1,hits,at)` | — |
| `np-generator-scan-motive` | EA: `block, ds`; LA: `lvls`; C: `ctor, ind, sctor`; N: `at, c, cls, first, hits, n_ihs, s` | `NpMinorScan(block,first,c,ctor,s+1,hits,at)` | — |
| `np-generator-minorslot` | L: `hdr_sort`; EA: `block`; C: `ctor`; N: `c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, s` | `NpMinorSlot(block,first,c,ctor,s)` | — |
| `np-generator-ihscan-nil` | EA: `block, ds`; LA: `lvls`; C: `ind, sctor`; N: `cls, first, i, n_ihs, s` | `NpIhScan(block,first,s,i,n_ihs,0,0)` | — |
| `np-generator-ihscan-hit` | EA: `block`; N: `cls, field, first, hits, i, l, s, t` | `NpIhScan(block,first,s,i,l,hits+1,cls)` | — |
| `np-generator-ihscan-miss` | EA: `block`; N: `cls, field, first, hits, i, l, s, t` | `NpIhScan(block,first,s,i,l,hits,t)` | — |
| `np-generator-fields-nil` | EA: `block, fvs`; N: `c, first, i, j, s` | `NpFieldsOf(block,first,c,j,s,fvs,i)` | — |
| `np-generator-fields-ord` | E: `f, w`; EA: `block, fvs`; N: `c, fidx, first, i, j, kt, ktele, s` | `NpFieldsOf(block,first,c,j,s,fvs,i)` | — |
| `np-generator-fields-rec` | E: `f, pres, w`; EA: `block, fvs, pds`; N: `c, fidx, first, i, j, s, t, tele` | `NpFieldsOf(block,first,c,j,s,fvs,i)` | — |
| `np-generator-formerty-member` | E: `former_ty, mtype`; EA: `block, ds`; LA: `lvls`; C: `ind, mslot`; N: `c, first, m_n_ctors, m_n_idx, n_ctors, n_idx, n_pc, t` | `NpFormerTy(block,first,c)` | — |
| `np-generator-formerty-outside` | E: `former_ty, pres, vtype`; EA: `all, block, ctors, ds, pds`; LA: `lvls`; C: `ind`; N: `arity, c, first, n_ctors, n_idx, n_pc, nparams, pn, v_n_idx` | `NpFormerTy(block,first,c)` | — |
| `np-generator-ctor-member` | E: `body, ce_type, ce_type_r, former_ty, ty_d, ty_n`; L: `hdr_sort`; EA: `block, ds, fvs`; LA: `lvls`; C: `ind, slot`; N: `c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, j, n_ctors, n_f, n_idx, n_pc, s, t` | `NpCtorGen(block,first,c,j)` | — |
| `np-generator-ctor-outside` | E: `at, body, former_ty, ty_d, ty_n, vtype`; L: `hdr_sort`; EA: `block, ds, fvs`; LA: `lvls`; C: `ind, parent, slot`; N: `arity, c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, j, n_ctors, n_f, n_idx, n_pc, s, v_nf, v_np` | `NpCtorGen(block,first,c,j)` | — |
| `np-generator-ctorgenall-nil` | E: `former_ty`; EA: `block, ds`; LA: `lvls`; C: `ind`; N: `c, first, member, n_ctors, n_idx, n_pc` | `NpCtorGenAll(block,first,c,n_ctors)` | — |
| `np-generator-ctorgenall-cons` | EA: `block`; N: `c, first, j` | `NpCtorGenAll(block,first,c,j)` | — |
