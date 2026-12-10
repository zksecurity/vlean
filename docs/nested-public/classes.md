# Nested public certificate: `classes` rules

Rule inventory of the `classes` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `classes.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-classes-findn-miss-end` | EA: `xs`; N: `j, v` | `NpFindN(xs,v,j)=j` | — |
| `np-classes-findn-hit` | E: `x`; EA: `xs`; N: `j, v` | `NpFindN(xs,v,j)=j` | — |
| `np-classes-findn-step` | E: `x`; EA: `xs`; N: `idx, j, v` | `NpFindN(xs,v,j)=idx` | — |
| `np-classes-crih-nil` | EA: `block, ds, fvs, mp`; LA: `lvls`; C: `ctor, ind`; N: `cls, d, first, l, motive, q, s` | `NpCRIh(block,first,mp,d,fvs,q,s,l)` | — |
| `np-classes-crih-hit` | E: `fv, h, h2, res, ty`; L: `hdr_sort`; EA: `args, args2, block, fvs, mp, pds`; N: `d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, l, pn, q, s, t` | `NpCRIh(block,first,mp,d,fvs,q,s,l)` | — |
| `np-classes-crih-skip-head` | E: `fv, h, res, ty`; EA: `args, block, fvs, mp, pds`; N: `d, first, l, pn, q, s` | `NpCRIh(block,first,mp,d,fvs,q,s,l)` | — |
| `np-classes-crih-skip-motive` | E: `fv, h, res, ty`; L: `hdr_sort`; EA: `args, block, fvs, mp, pds`; N: `d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, l, low, pn, q, s` | `NpCRIh(block,first,mp,d,fvs,q,s,l)` | — |
| `np-classes-crih-skip-noargs` | E: `fv, h, res, ty`; L: `hdr_sort`; EA: `args, block, fvs, mp, pds`; N: `d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, l, pn, q, s, t` | `NpCRIh(block,first,mp,d,fvs,q,s,l)` | — |
| `np-classes-crih-skip-lasthead` | E: `fv, h, h2, res, ty`; L: `hdr_sort`; EA: `args, args2, block, fvs, mp, pds`; N: `d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, l, pn, q, s, t` | `NpCRIh(block,first,mp,d,fvs,q,s,l)` | — |
| `np-classes-crih-skip-below` | E: `fv, h, h2, res, ty`; L: `hdr_sort`; EA: `args, args2, block, fvs, mp, pds`; N: `d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, l, pn, q, s, t` | `NpCRIh(block,first,mp,d,fvs,q,s,l)` | — |
| `np-classes-crminor` | E: `concl, dom, h, h2, res`; L: `hdr_sort`; EA: `args, args2, block, ds, fvs, mp, pds`; LA: `lvls`; C: `ind`; N: `c, d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, n, n_ihs, s` | `NpCRMinor(block,first,mp,d,dom,s)` | — |
| `np-classes-npc-member` | L: `hdr_sort`; EA: `block`; C: `i`; N: `first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive` | `NpNPc(block,first,i)=hdr_n_p` | — |
| `np-classes-npc-ind` | E: `ty`; EA: `all, block, ctors`; C: `i`; N: `arity, first, n_idx, nparams` | `NpNPc(block,first,i)=nparams` | — |
| `np-classes-npc-other-kind` | EA: `block`; C: `i`; N: `first` | `NpNPc(block,first,i)=0` | — |
| `np-classes-npc-other-block` | EA: `block`; C: `i`; N: `first` | `NpNPc(block,first,i)=0` | — |
| `np-classes-crslots-nil` | E: `e`; L: `hdr_sort`; EA: `block, mp`; N: `d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, s` | `NpCRSlots(block,first,0,mp,d,e,s)` | — |
| `np-classes-crslots-motive` | E: `body, body2, dom, e, fv, h, res, x`; L: `hdr_sort`; EA: `args, block, bs, ds, mp, mp2`; C: `ctor`; N: `d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, m, n, n_ihs, npc, s` | `NpCRSlots(block,first,n,mp,d,e,s)` | — |
| `np-classes-crslots-minor` | E: `body, body2, dom, e, fv, res`; EA: `block, bs, mp`; N: `d, first, m, n, s` | `NpCRSlots(block,first,n,mp,d,e,s)` | — |
| `np-classes-crrecall-nil` | EA: `block`; N: `first` | `NpCRRecAll(block,first,0)` | — |
| `np-classes-crrecall-step` | EA: `block`; N: `first, r` | `NpCRRecAll(block,first,r+1)` | — |
| `np-classes-cread` | E: `body, gty, ty`; L: `hdr_sort`; EA: `block, fvs, nil`; C: `rslot`; N: `cls, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, n_rules, r_n_idx, tgt` | `NpCRead(block,first)` | — |
| `np-classes-memscan-nil` | EA: `block`; N: `first, t` | `NpMemScan(block,first,t,0)=0` | — |
| `np-classes-memscan-hit` | E: `former_ty`; EA: `block, ds`; LA: `lvls`; C: `ind`; N: `c, first, hits, n_ctors, n_idx, n_pc, t` | `NpMemScan(block,first,t,c+1)=hits+1` | — |
| `np-classes-memscan-miss` | E: `former_ty`; EA: `block, ds`; LA: `lvls`; C: `ind`; N: `c, first, hits, member, n_ctors, n_idx, n_pc, t` | `NpMemScan(block,first,t,c+1)=hits` | — |
| `np-classes-memscanall-nil` | EA: `block`; N: `first` | `NpMemScanAll(block,first,0)` | — |
| `np-classes-memscanall-step` | L: `hdr_sort`; EA: `block`; N: `first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, t` | `NpMemScanAll(block,first,t+1)` | — |
