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
| `np-generator-fields-nil` | E: `gty_d, gty_n`; EA: `block, fvs`; C: `gslot`; N: `c, first, gs, i, j, n_f, s` | `NpFieldsOf(block,first,c,j,s,fvs,i)` | — |
| `np-generator-fields-ord` | E: `f, w`; EA: `block, fvs`; N: `c, fidx, first, i, j, kt, ktele, s` | `NpFieldsOf(block,first,c,j,s,fvs,i)` | — |
| `np-generator-fields-rec` | E: `f, pres, w`; EA: `block, fvs, pds`; N: `c, fidx, first, i, j, s, t, tele` | `NpFieldsOf(block,first,c,j,s,fvs,i)` | — |
| `np-generator-formerty-member` | E: `former_ty, mtype`; EA: `block, ds`; LA: `lvls`; C: `ind, mslot`; N: `c, first, m_n_ctors, m_n_idx, n_ctors, n_idx, n_pc, t` | `NpFormerTy(block,first,c)` | — |
| `np-generator-formerty-outside` | E: `former_ty, pres, vtype`; EA: `all, block, ctors, ds, pds`; LA: `lvls`; C: `ind`; N: `arity, c, first, n_ctors, n_idx, n_pc, nparams, pn, v_n_idx` | `NpFormerTy(block,first,c)` | — |
| `np-generator-ctor-member` | E: `body, ce_type, ce_type_r, former_ty, ty_d, ty_n`; L: `hdr_sort`; EA: `block, ds, fvs`; LA: `lvls`; C: `ind, slot`; N: `c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, j, n_ctors, n_f, n_idx, n_pc, s, t` | `NpCtorGen(block,first,c,j)` | — |
| `np-generator-ctor-outside` | E: `at, body, former_ty, ty_d, ty_n, vtype`; L: `hdr_sort`; EA: `block, ds, fvs`; LA: `lvls`; C: `ind, parent, slot`; N: `arity, c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, j, n_ctors, n_f, n_idx, n_pc, s, v_nf, v_np` | `NpCtorGen(block,first,c,j)` | — |
| `np-generator-ctorgenall-nil` | E: `former_ty`; EA: `block, ds`; LA: `lvls`; C: `ind`; N: `c, first, member, n_ctors, n_idx, n_pc` | `NpCtorGenAll(block,first,c,n_ctors)` | — |
| `np-generator-ctorgenall-cons` | EA: `block`; N: `c, first, j` | `NpCtorGenAll(block,first,c,j)` | — |
| `np-generator-major` | E: `body, former_ty, head, maj, ty`; EA: `args, block, ds, ifs`; LA: `lvls`; C: `ind`; N: `c, d, first, member, n_ctors, n_idx, n_pc` | `NpMajorAt(block,first,c,d,ifs,maj)` | — |
| `np-generator-motivety` | E: `body, maj, out, srt`; L: `hdra_elim`; EA: `block, doms, enil, hdra_chs, hdra_holes, hdra_member_apps, hdra_names, hdra_params, hdra_phs, hdra_recs, hdra_t_holes, ifs`; LA: `hdra_id_lv, hdra_rec_lv, hdra_sh_lv, lnil`; N: `c, d, first` | `NpMotiveTy(block,first,c,d,out)` | — |
| `np-generator-ihparts` | E: `former_ty, head, leaf, w`; EA: `args, block, ds, idx, xs`; LA: `lvls`; C: `ind`; N: `d, first, member, n_ctors, n_idx, n_pc, t, tele` | `NpIhParts(block,first,t,tele,w,d,xs,idx)` | — |
| `np-generator-minorty` | E: `capp, chead, concl, former_ty, mme, mmv, msz, out, res, rest, rh, ty_d, ty_n`; L: `hdr_sort, mz`; EA: `acc, block, cargs, doms, ds, enil, fdoms, fvs, margs, mmp, rargs, ridx, ws`; LA: `lnil, lvls`; C: `ind, slot`; N: `c, d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, j, member, ms, n_ctors, n_f, n_idx, n_pc, s` | `NpMinorTy(block,first,c,j,d,out)` | — |
| `np-generator-minorihs-nil` | EA: `acc, block, fvs, ws`; N: `c, d, first, j` | `NpMinorIhs(block,first,c,j,d,fvs,ws,0,acc)` | — |
| `np-generator-minorihs-ord` | EA: `acc, block, fvs, ws`; N: `c, d, first, i, j, kt, ktele` | `NpMinorIhs(block,first,c,j,d,fvs,ws,i+1,acc)` | — |
| `np-generator-minorihs-rec` | E: `body, f, fx, ih, mme, mmv, msz, ty_d, ty_n, w`; L: `hdr_sort, mz`; EA: `acc, acc2, block, enil, fvs, idx, margs, mmp, ws, xdoms, xs`; LA: `lnil`; C: `slot`; N: `c, d, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, i, j, ms, n_f, s, t, tele` | `NpMinorIhs(block,first,c,j,d,fvs,ws,i+1,acc2)` | — |
| `np-generator-pre-motive` | E: `out`; L: `hdr_sort`; EA: `block, ds, mp, pre, pvars, sb`; LA: `lvls`; C: `ind, sctor`; N: `cls, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, n_ihs, s` | `NpPreOk(block,first,s)` | — |
| `np-generator-pre-minor` | E: `out`; L: `hdr_sort`; EA: `block, ds, pre, pvars, sb`; LA: `lvls`; C: `ind, sctor`; N: `cls, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, n_ihs, s, x` | `NpPreOk(block,first,s)` | — |
| `np-generator-prefind-hit` | E: `ty_d, ty_n`; EA: `block`; C: `ctor`; N: `c, first, j, n_f, s` | `NpPreFind(block,first,c,ctor,j,j)` | — |
| `np-generator-prefind-miss` | E: `ty_d, ty_n`; EA: `block`; C: `ctor, slot`; N: `c, first, j, n_f, s, x` | `NpPreFind(block,first,c,ctor,j,x)` | — |
| `np-generator-preall-nil` | EA: `block`; N: `first` | `NpPreAll(block,first,0)` | — |
| `np-generator-preall-step` | EA: `block`; N: `first, i` | `NpPreAll(block,first,i+1)` | — |
| `np-generator-rectype` | E: `body, maj, mme, mmv, msz, out, t`; L: `hdr_sort, mz`; EA: `block, doms, enil, idoms, ifs, margs, mmp, pdoms, pre, pvars`; LA: `lnil`; N: `c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, ms` | `NpGenRecTy(block,first,c,out)` | — |
| `np-generator-recofscan-nil` | EA: `block`; N: `first, t` | `NpRecOfScan(block,first,t,0)` | — |
| `np-generator-recofscan-miss` | E: `gty, rty`; EA: `block`; C: `slot`; N: `cls, first, n_idx, n_rules, r, t, tgt` | `NpRecOfScan(block,first,t,r+1)` | — |
| `np-generator-recof` | E: `gty, rty`; EA: `block`; C: `slot`; N: `first, n_idx, n_rules, r, t, tgt` | `NpRecOf(block,first,t,slot)` | — |
| `np-generator-rule` | E: `body, obody, out, rest, sv, sz, ty_d, ty_n`; L: `hdr_sort, z`; EA: `acc, args, block, doms, ds, enil, fdoms, fvs, pre, pvars, ws`; LA: `lnil, lvls, rlvls`; C: `ind, slot`; N: `c, first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive, j, n_f, n_ihs, rs, s` | `NpGenRule(block,first,c,j,rlvls,out)` | — |
| `np-generator-ruleihs-nil` | EA: `acc, block, fvs, pvars, ws`; LA: `rlvls`; N: `c, first, j` | `NpRuleIhs(block,first,c,j,rlvls,fvs,ws,pvars,0,acc)` | — |
| `np-generator-ruleihs-ord` | EA: `acc, block, fvs, pvars, ws`; LA: `rlvls`; N: `c, first, i, j, kt, ktele` | `NpRuleIhs(block,first,c,j,rlvls,fvs,ws,pvars,i+1,acc)` | — |
| `np-generator-ruleihs-rec` | E: `body, f, fx, head, ih, ty_d, ty_n, w`; EA: `acc, acc2, block, cargs, enil, fvs, hpvars, idx, pargs, pre, pvars, ws, xdoms, xs`; LA: `lnil, rlvls`; C: `rslot, slot`; N: `c, first, i, j, n_f, s, t, tele` | `NpRuleIhs(block,first,c,j,rlvls,fvs,ws,pvars,i+1,acc2)` | — |
| `np-generator-genstep-nil` | L: `hdr_sort`; EA: `block`; N: `first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive` | `NpGenStep(block,first,hdr_n_cls)` | — |
| `np-generator-genstep-step` | EA: `block`; N: `c, first` | `NpGenStep(block,first,c)` | — |
| `np-generator-gen` | L: `hdr_sort, hdra_elim`; EA: `block, enil, hdra_chs, hdra_holes, hdra_member_apps, hdra_names, hdra_params, hdra_phs, hdra_recs, hdra_t_holes, pmap, pre, pvars, sb`; LA: `hdra_id_lv, hdra_rec_lv, hdra_sh_lv, lnil`; N: `first, hdr_is_prop, hdr_k, hdr_large, hdr_n_aux, hdr_n_cls, hdr_n_minors, hdr_n_p, hdr_n_recs, hdr_n_rules_tot, hdr_n_slots, hdr_n_tbls, hdr_nu, hdr_q, hdr_rec_prefix, hdr_recursive` | `NpGen(block,first)` | — |
