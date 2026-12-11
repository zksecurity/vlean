# Nested public certificate: `seal` rules

Rule inventory of the `seal` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `seal.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-seal-member` | E: `major, major_dom, major_head, open_body, rec_gty, rec_type, strip_body, tele_res, type, type_r, typed_sort`; L: `elim, sort`; EA: `block, chs, holes, major_args, major_lead, memberapps, names, params, phs, recs, strip_ds, tele_ds, tholes`; LA: `idlv, reclv, shlv`; C: `rec_slot, slot`; N: `first, isprop, k, large, naux, ncls, nctors, nidx, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, rec_cls, rec_nidx, rec_nrules, rec_tgt, recprefix, recursive, t, typed_h` | `NpMemOk(block,first,t)` | — |
| `np-seal-memidx-nil` | EA: `block`; N: `first, t` | `NpMemIdx(block,first,t,0)` | — |
| `np-seal-memidx-step` | E: `fv, fv_type, inf_sort, trest, type, type_r`; L: `sort`; EA: `block, tfvs`; C: `slot`; N: `first, i, inf_h, isprop, k, large, naux, ncls, nctors, nidx, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t` | `NpMemIdx(block,first,t,i+1)` | — |
| `np-seal-ctor` | E: `ctor_type, ctor_type_r, heads_body, heads_head, open_head, open_resid, open_rest, open_tbody, strip_body, strip_head, type, type_r, typed_sort`; L: `elim, sort`; EA: `block, chs, heads_args, holes, memberapps, names, open_args, open_idx, open_ps, open_xs, params, phs, recs, strip_args, strip_pre, strip_ps, tholes`; LA: `idlv, reclv, shlv`; C: `ctor, slot`; N: `first, isprop, j, k, large, naux, ncls, nctors, nf, nidx, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t, typed_h` | `NpCtorOk(block,first,t,j)` | — |
| `np-seal-recflag-nil` | EA: `block`; N: `first` | `NpRecFlag(block,first,0,0,0)` | — |
| `np-seal-recflag-step` | E: `ctor_type, ctor_type_r`; EA: `block`; C: `ctor`; N: `acc, bit, first, j, nf, t` | `NpRecFlag(block,first,t,j+1,or(acc,bit))` | — |
| `np-seal-recflag-next` | E: `type, type_r`; L: `sort`; EA: `block`; C: `slot`; N: `acc, first, isprop, k, large, naux, ncls, nctors, nidx, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t` | `NpRecFlag(block,first,t+1,0,acc)` | — |
| `np-seal-recflag-close` | E: `type, type_r`; L: `sort`; EA: `block`; C: `slot`; N: `acc, first, isprop, k, large, naux, ncls, nctors, nidx, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive, t` | `NpRecFlag(block,first,k,0,recursive)` | — |
| `np-seal-memokall-nil` | EA: `block`; N: `first` | `NpMemOkAll(block,first,0)` | — |
| `np-seal-memokall-step` | EA: `block`; N: `first, t` | `NpMemOkAll(block,first,t+1)` | — |
| `np-seal-ctorokall-nil` | EA: `block`; N: `first` | `NpCtorOkAll(block,first,0,0)` | — |
| `np-seal-ctorokall-step` | EA: `block`; N: `first, j, t` | `NpCtorOkAll(block,first,t,j+1)` | — |
| `np-seal-ctorokall-next` | E: `type, type_r`; EA: `block`; C: `slot`; N: `first, nctors, nidx, t` | `NpCtorOkAll(block,first,t+1,0)` | — |
| `np-seal-seedall-nil` | EA: `block`; N: `first` | `NpSeedAll(block,first,0)` | — |
| `np-seal-seedall-member` | E: `former_ty`; EA: `block, ds`; LA: `lvls`; C: `ind`; N: `c, cls_nctors, cls_nidx, first, member, npc` | `NpSeedAll(block,first,c+1)` | — |
| `np-seal-seedall-outside` | EA: `block`; N: `c, first` | `NpSeedAll(block,first,c+1)` | — |
| `np-seal-auxall-nil` | EA: `block`; N: `first` | `NpAuxAll(block,first,0)` | — |
| `np-seal-auxall-step` | E: `rec_gty, rec_type`; L: `sort`; EA: `block`; C: `m, rec_slot`; N: `a, first, gnctors, gnp, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, rec_cls, rec_nidx, rec_nrules, rec_tgt, recprefix, recursive` | `NpAuxAll(block,first,a+1)` | — |
| `np-seal-ok-header` | L: `sort`; EA: `block`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpOk(block,first,0)` | — |
| `np-seal-ok-members` | L: `sort`; EA: `block`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpOk(block,first,1)` | — |
| `np-seal-ok-ctors` | L: `sort`; EA: `block`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpOk(block,first,2)` | — |
| `np-seal-ok-classes` | EA: `block`; N: `first` | `NpOk(block,first,3)` | — |
| `np-seal-ok-root` | L: `sort`; EA: `block`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpOk(block,first,4)` | — |
| `np-seal-ok-gen` | EA: `block`; N: `first` | `NpOk(block,first,5)` | — |
| `np-seal-ok-recs` | EA: `block`; N: `first` | `NpOk(block,first,6)` | — |
| `np-seal-ok-tables` | EA: `block`; N: `first` | `NpOk(block,first,7)` | — |
| `np-seal-ok-iota` | L: `sort`; EA: `block`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpOk(block,first,8)` | — |
| `np-seal-ok-aux` | L: `sort`; EA: `block`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive` | `NpOk(block,first,9)` | — |
| `np-seal-certified` | EA: `block`; N: `first` | `NpCertified(block,first)` | — |
| `np-seal-spec-nil` | L: `sort`; EA: `block`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, q, recprefix, recursive`; D: `chain` | `NpSpec(block,first,0,0,chain,0)` | — |
| `np-seal-spec-ctor-nil` | E: `entry, type, type_r`; EA: `block`; C: `parent, slot`; AX: `type_axioms`; N: `first, nctors, nidx, t`; D: `chain, relative` | `NpCtorSpec(block,first,t,0,chain,type_axioms)` | — |
| `np-seal-spec-ctor-step` | E: `ctor_type, ctor_type_r, entry`; EA: `block`; C: `ctor, parent`; AX: `next_axioms, prior_axioms, type_axioms`; N: `first, j, nf, t`; D: `chain, previous, relative` | `NpCtorSpec(block,first,t,j+1,chain,next_axioms)` | — |
| `np-seal-spec-member` | E: `type, type_r`; EA: `block`; C: `slot`; AX: `member_axioms, next_axioms, prior_axioms`; N: `first, nctors, nidx, offset, t`; D: `ctor_spec, previous` | `NpSpec(block,first,t+1,offset+nctors,member_spec,next_axioms)` | — |
| `np-seal-spec-root` | EA: `block`; AX: `ax`; N: `first, offset`; D: `chain` | `NpBlockRoot(block,first,chain,ax)` | — |
| `np-seal-adm` | L: `sort`; EA: `block`; AX: `block_axioms`; N: `first, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, offset, q, recprefix, recursive`; D: `chain, root` | `NpAnchor(block,first,q), NpOuter(block,first,0,0,0,block_header)` @r | — |
| `np-seal-publish-type` | E: `entry, rec_gty, rec_type`; L: `sort`; EA: `block`; C: `c, rec_slot`; AX: `ax, ctor_axioms`; N: `first, i, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, offset, q, rec_cls, rec_nidx, rec_nrules, rec_tgt, recprefix, recursive, total`; D: `ctor_spec, root, rules, seed, spec` | `Admitted+ConstType+Address+ExportCore(c, rec_slot), IndData(c), RecData(rec_slot), InterfaceFields(c, rec_slot), NpOuter(block,first,i+1), NpInner(block,first,i,0)` @r | — |
| `np-seal-publish-aux` | E: `entry, rec_gty, rec_type`; L: `sort`; EA: `block`; C: `c, rec_slot`; AX: `ax`; N: `first, i, isprop, k, large, naux, ncls, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, offset, q, rec_cls, rec_nidx, rec_nrules, rec_ones, rec_tens, rec_tgt, rec_two_digits, recprefix, recursive, total`; D: `root, rules, seed, spec` | `Admitted+ConstType+Address+ExportCore(rec_slot), RecData(rec_slot), InterfaceFields(rec_slot), NpOuter(block,first,i+1), NpInner(block,first,i,0)` @r | — |
| `np-seal-publish-ctor` | E: `ctor_type, ctor_type_r, gen, rec_gty, rec_type, rhs`; L: `sort`; EA: `block`; C: `ctor, rec_slot`; AX: `ax`; N: `first, i, isprop, j, k, large, naux, ncls, nf, nfields, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, offset, q, rec_cls, rec_nidx, rec_nrules, rec_tgt, recprefix, recursive`; D: `next, previous, root` | `Admitted+ConstType+Address+ExportCore(ctor), CtorData(ctor), InterfaceFields(ctor), InterfaceRule(rec_slot,j), RecItem(rec_slot,j), NpInner(block,first,i,j+1)` @r | — |
| `np-seal-publish-rule` | E: `gen, rec_gty, rec_type, rhs`; L: `sort`; EA: `block`; C: `ctor, rec_slot`; AX: `ax`; N: `first, i, isprop, j, k, large, naux, ncls, nfields, nminors, np, nrecs, nrulestot, nslots, ntbls, nu, offset, q, rec_cls, rec_nidx, rec_nrules, rec_tgt, recprefix, recursive`; D: `next, previous, root` | `InterfaceRule(rec_slot,j), RecItem(rec_slot,j), NpInner(block,first,i,j+1)` @r | — |
