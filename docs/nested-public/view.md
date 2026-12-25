# Nested public certificate: `view` rules

Rule inventory of the `view` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `view.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-view-ctorlist-nil` | C: `c`; EA: `cs` | `NpCtorList(c,0,cs)` | — |
| `np-view-ctorlist-step` | C: `c, k`; E: `x`; EA: `cs, p`; LA: `lnil`; N: `j` | `NpCtorList(c,j+1,cs)` | — |
| `np-view-blocktype` | C: `c`; D: `interfaces, root`; N: `count, i, params, u` | `BlockType(bound_root(root,interfaces),u,params,count,i,c)` | — |
| `np-view-all-nil` | D: `root`; EA: `all`; N: `count, first` | `NpAll(root,count,first,0,all)` | — |
| `np-view-all-step` | C: `c`; D: `root`; E: `x`; EA: `all, p`; LA: `lnil`; N: `count, first, j, np, u` | `NpAll(root,count,first,j+1,all)` | — |
| `np-view-src-thm` | C: `c`; E: `t`; EA: `block`; N: `first, u` | `NpViewAny(block,first,0,c,u,t)` @r | 0: `ConstType(c)=(u,t)` |
| `np-view-src-ind` | C: `c`; D: `root`; E: `t`; EA: `all, block, ctors`; N: `count, first, i, nctors, nidx, np, rec, u` | `NpViewInd(block,first,0,c,u,t,np,nidx,all,ctors)` @r | 0: `ConstType(c)=(u,t)`; 1: `IndData(c)=(np,nidx,nctors,rec)` |
| `np-view-src-ctor` | C: `ind, k`; D: `root`; E: `t`; EA: `block`; N: `count, first, i, j, nf, np, u` | `NpViewCtor(block,first,0,k,u,t,np,nf,ind)` @r | 0: `ConstType(k)=(u,t)`; 1: `CtorData(k)=(np,nf)` |
| `np-view-src-alias` | C: `c, target`; E: `t, v`; EA: `block`; L: `s`; LA: `lnil`; N: `first` | `NpViewDefn(block,first,0,c,0,t,v)` @r | 0: `ConstType(c)=(0,t)`; 1: `ConstValue(c)=v` |
| `np-view-src-defn` | C: `c`; E: `t, v`; EA: `block`; N: `first, u` | `NpViewDefn(block,first,0,c,u,t,v)` @r | 0: `ConstType(c)=(u,t)`; 1: `ConstValue(c)=v` |
| `np-view-not-ind` | C: `c`; EA: `block`; N: `first` | `NpViewNot(block,first,c,0)` @r | — |
| `np-view-not-ctor` | C: `c`; EA: `block`; N: `first` | `NpViewNot(block,first,c,2)` @r | — |
| `np-view-not-defn-kind` | C: `c`; EA: `block`; N: `first` | `NpViewNot(block,first,c,3)` @r | — |
| `np-view-not-defn-natop` | C: `c`; EA: `block`; N: `class, elim, first` | `NpViewNot(block,first,c,3)` @r | — |
| `np-view-not-defn-elim` | C: `c`; EA: `block`; N: `class, first` | `NpViewNot(block,first,c,3)` @r | — |
| `np-view-not-late` | C: `c`; EA: `block`; N: `first, tag` | `NpViewNot(block,first,c,tag)` @r | — |
| `np-view-annrole-two` | C: `c`; EA: `block`; N: `first` | `NpAnnRole(block,first,c,2)` @r | — |
| `np-view-annrole-one` | C: `c`; EA: `block`; N: `first` | `NpAnnRole(block,first,c,1)` @r | — |
| `np-view-lit-nat` | C: `c, nat_succ, nat_zero`; E: `t, t_succ, t_zero`; EA: `block`; N: `first` | `NpLit(block,first,0,c)` @r | 0: `ConstType(c)=(0,t)`; 1: `ConstType(nat_zero)=(0,t_zero)`; 2: `ConstType(nat_succ)=(0,t_succ)` |
| `np-view-lit-str` | C: `c, char_of_nat, list_cons, list_nil, nat_succ, nat_zero, string_of_list`; E: `t, t_succ, t_zero`; EA: `block`; N: `first` | `NpLit(block,first,1,c)` @r | 0: `ConstType(c)=(0,t)`; 1: `ConstType(nat_zero)=(0,t_zero)`; 2: `ConstType(nat_succ)=(0,t_succ)`; 3: `ConstType(string_of_list)=(0,Slot[string_of_list].type)`; 4: `ConstType(list_nil)=(1,Slot[list_nil].type)`; 5: `ConstType(list_cons)=(1,Slot[list_cons].type)`; 6: `ConstType(char_of_nat)=(0,Slot[char_of_nat].type)` |
| `np-view-blk-former` | C: `slot`; E: `type, typer`; EA: `block`; L: `sort`; N: `first, isprop, k, large, naux, ncls, nctors, nidx, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t` | `NpViewAny(block,first,1,slot,nu,type)` | — |
| `np-view-blk-ctor` | C: `slot`; E: `type, typer`; EA: `block`; L: `sort`; N: `first, isprop, j, k, large, naux, ncls, nf, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t` | `NpViewAny(block,first,2,slot,nu,type)` | — |
| `np-view-gen-rec` | C: `slot`; E: `gty, type`; EA: `block`; L: `sort`; N: `cls, first, isprop, k, large, naux, ncls, nidx, nminors, np, nrecs, nrules, nrulestot, nslots, ntbls, nu, q, r, recprefix, recursive, tgt` | `NpViewAny(block,first,3,slot,nu+large,gty)` | — |
| `np-view-stage-src-family` | C: `c`; E: `t`; EA: `block`; N: `first, s, u` | `NpStage(block,first,s,c,1)` @r | 0: `ConstType(c)=(u,t)` |
| `np-view-stage-src-stuck` | C: `c`; E: `t`; EA: `block`; N: `first, s, u` | `NpStage(block,first,s,c,0)` @r | 0: `ConstType(c)=(u,t)` |
| `np-view-stage-blk` | C: `slot`; E: `type, typer`; EA: `block`; N: `first, nctors, nidx, s, t` | `NpStage(block,first,s,slot,1)` | — |
