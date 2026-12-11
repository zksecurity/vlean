# Nested public certificate: `iota` rules

Rule inventory of the `iota` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `iota.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-iota-fire-plain` | E: `gty, ty`; EA: `block`; L: `h_sort`; C: `slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, n_idx, n_rules, r, tgt` | `NpFire(block,first,r,0,0,0)` | — |
| `np-iota-fire-nested` | E: `body, dom, gty, head, ty`; EA: `args, block, ea, kept, pins, pre`; L: `h_sort`; LA: `la, us`; C: `slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, m, n_idx, n_rules, r, short, tgt` | `NpFire(block,first,r,1,us,pins)` | — |
| `np-iota-fire-fb-short` | E: `gty, res, ty`; EA: `block, ds`; L: `h_sort`; C: `slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, n_idx, n_rules, np, r, tgt` | `NpFire(block,first,r,0,0,0)` | — |
| `np-iota-fire-fb-nopi` | E: `body, gty, ty`; EA: `block, pre`; L: `h_sort`; C: `slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, n_idx, n_rules, r, tgt` | `NpFire(block,first,r,0,0,0)` | — |
| `np-iota-fire-fb-nohead` | E: `body, dom, gty, head, ty`; EA: `args, block, pre`; L: `h_sort`; C: `slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, n_idx, n_rules, r, tgt` | `NpFire(block,first,r,0,0,0)` | — |
| `np-iota-frame` | E: `bh, body, d, dres, gty, rest, ty`; EA: `bargs, block, dds, doms, pre`; L: `h_sort, u`; C: `slot`; N: `cls, dn, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, k, n_idx, n_rules, r, tgt` | `NpIotaFrame(block,first,r,pre,doms,body,u)` | — |
| `np-iota-minors-nil` | EA: `acc, block`; N: `first, mot, r` | `NpMinors(block,first,r,mot,0,acc)` | — |
| `np-iota-minors-hit` | E: `body, d, head, qv, res`; EA: `acc, acc2, block, doms, ds, hargs, pre`; L: `u`; N: `first, m, mot, n, q, r` | `NpMinors(block,first,r,mot,q+1,acc2)` | — |
| `np-iota-minors-miss-before` | E: `body, d, head, res`; EA: `acc, block, doms, ds, hargs, pre`; L: `u`; N: `first, m, mot, n, q, r` | `NpMinors(block,first,r,mot,q+1,acc)` | — |
| `np-iota-minors-miss-index` | E: `body, d, head, res`; EA: `acc, block, doms, ds, hargs, pre`; L: `u`; N: `first, m, mot, n, q, r` | `NpMinors(block,first,r,mot,q+1,acc)` | — |
| `np-iota-minors-other` | E: `body, d, head, res`; EA: `acc, block, doms, ds, hargs, pre`; L: `u`; N: `first, mot, n, q, r` | `NpMinors(block,first,r,mot,q+1,acc)` | — |
| `np-iota-partsof` | E: `bh, body, d, gen, gty, ib, ih, inner, mdom, mh, qv, rhs, ty`; EA: `acc, bargs, block, doms, ds2, ea, fd, fd0, iargs, idx, it, margs, params, pk, pre`; L: `h_sort, u`; LA: `la, us`; C: `ctor, slot`; N: `cls, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, i, k, m, n2, n_idx, n_rules, nf, q, r, short, tgt` | `NpPartsOf(block,first,r,i,fd,idx,us,params)` | — |
| `np-iota-partsat-plain` | E: `cbody, ch, concl, ct, ctype, gen, gty, inst, rhs, ty`; EA: `block, cargs, cpre, fd, idx, ps, rev`; L: `h_sort`; LA: `lv`; C: `ctor, slot`; N: `arity, cls, cnf, cnp, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, i, n_idx, n_rules, nf, r, tgt` | `NpPartsAt(block,first,r,i,fd,idx,lv,ps)` | — |
| `np-iota-partsat-nested` | E: `cbody, ch, concl, ct, ctype, gen, gty, inst, rhs, ty`; EA: `block, cargs, cpre, fd, idx, pins, rev`; L: `h_sort`; LA: `lvls`; C: `ctor, slot`; N: `arity, cls, cnf, cnp, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, i, n_idx, n_rules, nf, r, tgt` | `NpPartsAt(block,first,r,i,fd,idx,lvls,pins)` | — |
| `np-iota-lvleql-nil` | EA: `as, block, bs`; N: `first, j` | `NpLvlEqL(block,first,as,bs,j)` | — |
| `np-iota-lvleql-cons` | E: `a, b`; EA: `as, block, bs`; N: `first, j` | `NpLvlEqL(block,first,as,bs,j)` | — |
| `np-iota-ann-levels` | E: `c, s`; EA: `block`; N: `first, h` | `NpAnnEq(block,first,h,s,c)` | — |
| `np-iota-ann-unary` | E: `a, c, hd, s`; EA: `block`; N: `first, h, h2` | `NpAnnEq(block,first,h,s,c)` | — |
| `np-iota-ann-binary` | E: `a, c, f1, hd, s, x`; EA: `block`; N: `first, h, h2` | `NpAnnEq(block,first,h,s,c)` | — |
| `np-iota-annl-nil` | EA: `as, block, bs`; N: `first, j` | `NpAnnL(block,first,as,bs,j)` | — |
| `np-iota-annl-cons` | E: `a, b`; EA: `as, block, bs`; N: `first, h, j` | `NpAnnL(block,first,as,bs,j)` | — |
| `np-iota-rule-levels` | E: `ctype, gen, rhs`; EA: `block, fd, fd2, idx, params`; LA: `us`; C: `ctor`; N: `arity, cnf, cnp, first, i, nf, r` | `NpIota(block,first,r,i)` | — |
| `np-iota-rule-ann` | E: `ct, ctype, gen, gty, pp, rhs, rr, ty`; EA: `block, fd, fd2, idx, params, pd, rd`; L: `h_sort`; LA: `lv, us`; C: `ctor, slot`; N: `arity, cls, cnf, cnp, first, h_is_prop, h_k, h_large, h_n_aux, h_n_cls, h_n_minors, h_n_p, h_n_recs, h_n_rules_tot, h_n_slots, h_n_tbls, h_nu, h_q, h_rec_prefix, h_recursive, i, n_idx, n_rules, nf, r, tgt` | `NpIota(block,first,r,i)` | — |
| `np-iota-iotaall-nil` | EA: `block`; N: `first` | `NpIotaAll(block,first,0,0)` | — |
| `np-iota-iotaall-step` | EA: `block`; N: `first, i, r` | `NpIotaAll(block,first,r,i+1)` | — |
| `np-iota-iotaall-next` | E: `gty, ty`; EA: `block`; C: `slot`; N: `cls, first, i, n_idx, n_rules, r, tgt` | `NpIotaAll(block,first,r+1,0)` | — |
