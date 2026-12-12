# Nested public certificate: `header` rules

Rule inventory of the `header` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `header.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-header-hdr` | EA: `block, chs, holes, memberapps, params, phs, pre, pvars, recs, tholes`; L: `elim, sort, zero`; LA: `idlv, reclv, shlv`; N: `eqres, first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpHdr(block,first,…)` | — |
| `np-header-close` | EA: `block`; L: `sort`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `—` | — |
| `np-header-mem` | C: `slot`; E: `app, head, th, type, typer, x`; EA: `block, chs, holes, memberapps, params, phs, recs, tholes`; L: `elim, sort`; LA: `idlv, lnil, reclv, shlv`; N: `first, isprop, k, large, naux, ncls, nctors, nidx, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t` | `NpMem(block,first,t,slot,nidx,nctors,type,typer)` | — |
| `np-header-ctor` | C: `mslot, slot`; E: `mtype, mtyper, type, typer`; EA: `block, chs, holes, memberapps, params, phs, recs, tholes`; L: `elim, sort`; LA: `idlv, reclv, shlv`; N: `first, isprop, j, k, large, mnctors, mnidx, naux, ncls, nf, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t` | `NpCtorE(block,first,t,j,slot,nf,type,typer)` | — |
| `np-header-rec-orig` | C: `mslot, slot`; E: `gty, mtype, mtyper, type, x`; EA: `block, chs, holes, memberapps, params, phs, recs, tholes`; L: `elim, sort`; LA: `idlv, lnil, reclv, shlv`; N: `a1, cls, first, isprop, k, large, naux, ncls, nidx, nminors, np, nrecs, nrules, nrulestot, nslots, ntbls, nu, q, r, recprefix, recursive, tgt` | `NpRecE(block,first,r,slot,nidx,r,nrules,type,cls,gty)` | — |
| `np-header-rec-aux` | C: `slot`; E: `gty, type, x`; EA: `block, chs, holes, memberapps, params, phs, recs, tholes`; L: `elim, sort`; LA: `idlv, lnil, reclv, shlv`; N: `a1, cls, first, isprop, k, large, naux, ncls, nidx, nminors, np, nrecs, nrules, nrulestot, nslots, ntbls, nu, q, r, recprefix, recursive, tgt` | `NpRecE(block,first,r,slot,nidx,k,nrules,type,cls,gty)` | — |
| `np-header-rule-orig` | C: `ctor`; E: `ctype, ctyper, gen, rhs`; EA: `block`; L: `sort`; N: `first, isprop, j, k, large, naux, ncls, nf, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, r, recprefix, recursive` | `NpRuleE(block,first,r,j,ctor,nf,rhs,gen)` | — |
| `np-header-rule-aux` | C: `ctor`; E: `gen, rhs`; EA: `block`; L: `sort`; N: `first, isprop, j, k, large, naux, ncls, nf, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, r, recprefix, recursive` | `NpRuleE(block,first,r,j,ctor,nf,rhs,gen)` | — |
| `np-header-slot-motive` | C: `ctor, ind`; E: `v, vty`; EA: `block, ds, pre, pvars`; L: `sort, vlv`; LA: `lvls`; N: `a1, a2, cls, first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, s` | `NpSlot(block,first,s,1,ind,lvls,ds,cls,ctor,0)` | — |
| `np-header-slot-minor` | C: `ctor, ind`; E: `v, vty`; EA: `block, ds, pre, pvars`; L: `sort, vlv`; LA: `lvls`; N: `a1, a2, cls, first, isprop, k, large, naux, ncls, nihs, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, s` | `NpSlot(block,first,s,0,ind,lvls,ds,cls,ctor,nihs)` | — |
| `np-header-ih` | EA: `block`; N: `cls, field, first, l, s` | `NpIh(block,first,s,l,field,cls)` | — |
| `np-header-cls` | C: `ind`; E: `formerty`; EA: `block, ds`; L: `sort`; LA: `lvls`; N: `a1, c, first, isprop, k, large, member, naux, ncls, nctors, nidx, nminors, np, npc, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpCls(block,first,c,ind,lvls,ds,npc,nidx,member,nctors,formerty)` | — |
| `np-header-clsctor` | C: `slot`; EA: `block`; N: `c, first, j, nf` | `NpClsCtor(block,first,c,j,slot,nf)` | — |
| `np-header-genctor` | C: `slot`; E: `tyd, tyn`; EA: `block`; N: `c, first, j, nf, s` | `NpGenCtor(block,first,c,j,slot,nf,tyd,tyn,s)` | — |
| `np-header-kind` | EA: `block`; N: `c, code, first, i, j, t, tele` | `NpKind(block,first,c,j,i,code,t,tele)` | — |
| `np-header-tbl` | C: `ctor`; EA: `block`; N: `first, member, nfields, t` | `NpTbl(block,first,t,member,ctor,nfields)` | — |
| `np-header-tblbody` | E: `body`; EA: `block`; N: `first, i, t` | `NpTblBody(block,first,t,i,body)` | — |
| `np-header-aux` | C: `m, slot`; E: `body, dom, gty, head, tail, type`; EA: `args, block`; L: `sort`; LA: `us`; N: `a, cls, first, gnctors, gnidx, gnp, grec, isprop, k, large, naux, ncls, nidx, nminors, np, nrecs, nrules, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, tgt` | `NpAux(block,first,a,m,gnp,gnctors)` @r | 0: `IndData(m)=(gnp,gnidx,gnctors,grec)` |
| `np-header-auxrule` | C: `ctor, m`; E: `gen, rhs`; EA: `block`; L: `sort`; N: `a, first, gnctors, gnp, isprop, j, k, large, naux, ncls, nf, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpAuxRule(block,first,a,j+1)` @r | 0: `CtorData(ctor)=(gnp,nf)` |
