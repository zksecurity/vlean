# Nested public certificate: `walk` rules

Rule inventory of the `walk` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `walk.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-walk-const` | E: `e, nf, w`; EA: `act, block, hchs, hholes, hmapps, hparams, hphs, hrecs, hth, names, p_b, p_h, p_k`; L: `helim, hsort`; LA: `hidlv, hreclv, hshlv`; N: `bit_e, dep, first, h, hisprop, hk, hlarge, hn, hnaux, hncls, hnminors, hnrecs, hnrules, hnslots, hntbls, hnu, hq, hrecpre, hrecursive, kb, n, n_p` | `NpWalkField(block,first,h,n,act,p_k,p_h,p_b,dep,kb,e,0,nf)` | — |
| `np-walk-pi` | E: `a, abs, b, b_prime, e, fv, nb, nf`; EA: `act, block, hchs, hholes, hmapps, hparams, hphs, hrecs, hth, names, p_b, p_h, p_k`; L: `helim, hsort`; LA: `hidlv, hreclv, hshlv`; N: `code, dep, first, h, h_prime, hh, hisprop, hk, hlarge, hnaux, hncls, hnminors, hnrecs, hnrules, hnslots, hntbls, hnu, hq, hrecpre, hrecursive, kb, m, n, n_p` | `NpWalkField(block,first,h,n,act,p_k,p_h,p_b,dep,kb,e,code,nf)` | — |
| `np-walk-hole` | C: `mem_slot`; E: `e, head, mem_ty, mem_ty_r, ty, w`; EA: `act, args, block, hchs, hholes, hmapps, hparams, hphs, hrecs, hth, names, p_b, p_h, p_k`; L: `helim, hsort`; LA: `hidlv, hreclv, hshlv`; N: `dep, first, h, hh, hisprop, hk, hlarge, hnaux, hncls, hnminors, hnrecs, hnrules, hnslots, hntbls, hnu, hq, hrecpre, hrecursive, i, kb, mem_n_ctors, mem_n_idx, n, n_p` | `NpWalkField(block,first,h,n,act,p_k,p_h,p_b,dep,kb,e,code(kb,i-n_p),w)` | — |
| `np-walk-frame-hole` | E: `e, head, hty, hv, pres, ty, w`; EA: `act, args, block, hchs, hholes, hmapps, hparams, hphs, hrecs, hth, names, p_b, p_h, p_k, pds`; L: `helim, hsort`; LA: `hidlv, hreclv, hshlv`; N: `dep, first, h, hh, hidx, hisprop, hk, hlarge, hnaux, hncls, hnminors, hnrecs, hnrules, hnslots, hntbls, hnu, hq, hrecpre, hrecursive, i, kb, n, n_p, pn` | `NpWalkField(block,first,h,n,act,p_k,p_h,p_b,dep,kb,e,3,w)` | — |
| `np-walk-cont` | C: `c`; E: `bz, cty, e, g0, hd, head, keyt, lty, v, w, x`; EA: `act, args, block, cs, ds, g_n, g_t, hchs, hholes, hmapps, hparams, hphs, hrecs, hth, idx, names, nil, p_b, p_h, p_k, xargs`; L: `helim, hsort`; LA: `hidlv, hreclv, hshlv, us`; N: `dep, first, h, h_prime, hh, hisprop, hk, hlarge, hnaux, hncls, hnminors, hnrecs, hnrules, hnslots, hntbls, hnu, hq, hrecpre, hrecursive, kb, lit, m, n, n_i, n_p, n_pc, st` | `NpWalkField(block,first,h,n,act,p_k,p_h,p_b,dep,kb,e,4+(kb!=0),w)` | — |
| `np-walk-frame` | C: `hc`; E: `g0, v_ty`; EA: `act, act_prime, all, bases, block, cs, cs0, ds, g_n, g_t, hchs, hholes, hmapps, holes, hparams, hphs, hrecs, hth, keys, mates, names, nil, p_b, p_b_prime, p_h, p_h_prime, p_k, p_k_prime, single, v_ctors`; L: `helim, hsort`; LA: `hidlv, hreclv, hshlv, us`; N: `first, h, h_prime, hisprop, hk, hlarge, hnaux, hncls, hnminors, hnrecs, hnrules, hnslots, hntbls, hnu, hq, hrecpre, hrecursive, m, n, n_p, v_arity, v_n_idx, v_nparams` | `NpWalkFrame(block,first,h,n,act,p_k,p_h,p_b,us,ds,g_n,g_t)` | — |
| `np-walk-ctors-nil` | EA: `act, block, cnames, cs, ds, holes, p_b, p_h, p_k`; LA: `us`; N: `first, from, h, hi, n` | `NpWalkCtors(block,first,h,n,act,p_k,p_h,p_b,hi,us,ds,cnames,holes,cs,from)` | — |
| `np-walk-ctors-cons` | C: `k`; E: `crest, cur, f_ty, rhead, rty, ssv, ti, x`; EA: `act, block, cnames, cs, ds, hchs, hholes, hmapps, holes, hparams, hphs, hrecs, hth, ks, names, nds, p_b, p_h, p_k, rargs, rds`; L: `helim, hsort, sv`; LA: `hidlv, hreclv, hshlv, us`; N: `f_arity, f_np, first, from, h, h1, h2, hi, hinf, hisprop, hk, hlarge, hnaux, hncls, hnminors, hnrecs, hnrules, hnslots, hntbls, hnu, hq, hrecpre, hrecursive, m1, m2, n, n_p, nf` | `NpWalkCtors(block,first,h,n,act,p_k,p_h,p_b,hi,us,ds,cnames,holes,cs,from)` | — |
| `np-walk-tele-nil` | E: `cur`; EA: `act, block, ks, nds, p_b, p_h, p_k`; N: `base, first, h, j, n, n_f` | `NpWalkTele(block,first,h,n,act,p_k,p_h,p_b,base,0,j,cur,ks,nds,cur)` | — |
| `np-walk-tele-cons` | E: `a, b, b_prime, cur, fv, kc, nd, res`; EA: `act, block, ks, ks_rest, nds, nds_rest, nil, p_b, p_h, p_k, sk, sn`; N: `base, code, first, h, h1, h3, j, m1, m3, n, n_rest` | `NpWalkTele(block,first,h,n,act,p_k,p_h,p_b,base,n_rest+1,j,cur,ks,nds,res)` | — |
| `np-walk-notin-nil` | E: `key`; EA: `act, block`; N: `first, j` | `NpNotIn(block,first,act,key,j)` | — |
| `np-walk-notin-snoc` | E: `key, x`; EA: `act, block`; N: `first, j` | `NpNotIn(block,first,act,key,j)` | — |
| `np-walk-progscoped-nil` | EA: `block, p_k`; N: `d, first, j` | `NpProgScoped(block,first,p_k,d,j)` | — |
| `np-walk-progscoped-snoc` | E: `head, kt`; EA: `args, block, p_k`; N: `d, first, j` | `NpProgScoped(block,first,p_k,d,j)` | — |
| `np-walk-grpcheck-nil` | EA: `block, ds, g_n, g_t`; LA: `us`; N: `first, hi_p, j` | `NpGrpCheck(block,first,hi_p,us,ds,g_n,g_t,j)` | — |
| `np-walk-grpcheck-step` | C: `cj`; E: `gj, tj`; EA: `block, ds, g_n, g_t`; LA: `us`; N: `first, hi_p, j, n_i` | `NpGrpCheck(block,first,hi_p,us,ds,g_n,g_t,j)` | — |
| `np-walk-grpnews-nil` | EA: `bases, block, ds, g_n, g_t, holes, keys`; LA: `us`; N: `first, hi_p, j` | `NpGrpNews(block,first,hi_p,us,ds,g_n,g_t,0,keys,holes,bases)` | — |
| `np-walk-grpnews-step` | C: `cj`; E: `base, cu, gj, hole, kt, tj`; EA: `bases, bases_prime, block, ds, g_n, g_t, holes, holes_prime, keys, keys_prime`; LA: `us`; N: `first, hi_p, j` | `NpGrpNews(block,first,hi_p,us,ds,g_n,g_t,j+1,keys_prime,holes_prime,bases_prime)` | — |
| `np-walk-u4-nil` | E: `cur`; EA: `block, ks, nds`; N: `first, hi, i` | `NpU4(block,first,hi,ks,nds,cur,i)` | — |
| `np-walk-u4-ord` | E: `cur, kc`; EA: `block, ks, nds`; N: `first, hi, i` | `NpU4(block,first,hi,ks,nds,cur,i)` | — |
| `np-walk-u4-rec` | E: `ct, cur, kc, sbody`; EA: `block, ks, nds, sds`; N: `code, first, hi, i` | `NpU4(block,first,hi,ks,nds,cur,i)` | — |
| `np-walk-u4-rec-short` | E: `ct, cur, kc, pres`; EA: `block, ks, nds, pds`; N: `code, first, hi, i, pn` | `NpU4(block,first,hi,ks,nds,cur,i)` | — |
| `np-walk-entry-ok` | C: `container, k, parent`; E: `body, head, ty`; EA: `args, block, ds`; N: `arity, first, nf, np` | `NpCtorEntry(block,first,container,k,1,np,nf)` | — |
| `np-walk-entry-none-name` | C: `container, k, parent`; E: `body, head, ty`; EA: `args, block, ds`; N: `arity, first, nf, np` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-entry-none-head` | C: `container, k, parent`; E: `body, head, ty`; EA: `args, block, ds`; N: `arity, first, nf, np` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-entry-none-short` | C: `container, k, parent`; E: `res, ty`; EA: `block, ds`; N: `arity, first, n, nf, np` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-entry-none-kind` | C: `container, k`; EA: `block`; N: `first` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-container-start` | C: `container`; E: `ty`; EA: `acc, all, block, ctors`; N: `arity, first, n_idx, nparams` | `NpContainer(block,first,container,0,acc,0)` | — |
| `np-walk-container-keep` | C: `container, k`; E: `entry, ty, x`; EA: `acc, acc_prime, all, block, ctors`; LA: `lnil`; N: `arity, first, first_pc, first_pc_prime, i, n_idx, nf, np, nparams` | `NpContainer(block,first,container,i+1,acc_prime,first_pc_prime)` | — |
| `np-walk-container-skip` | C: `container, k`; E: `ty, x`; EA: `acc, all, block, ctors`; N: `arity, first, first_pc, i, n_idx, nparams` | `NpContainer(block,first,container,i+1,acc,first_pc)` | — |
| `np-walk-container-res-empty` | C: `container`; E: `ty`; EA: `acc, all, block, ctors`; N: `arity, first, first_pc, i, n_idx, nparams` | `NpContainerRes(block,first,container,nparams,acc)` | — |
| `np-walk-container-res-some` | C: `container`; E: `ty`; EA: `acc, all, block, ctors`; N: `arity, first, first_pc, i, n_idx, nparams` | `NpContainerRes(block,first,container,first_pc,acc)` | — |
