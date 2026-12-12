# Nested public certificate: `infer` rules

Rule inventory of the `infer` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `infer.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-infer-sort` | E: `e, ty`; L: `su, u`; EA: `block`; N: `b, d, first, h` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-fvar` | E: `e, ty`; EA: `block`; N: `b, d, first, h, i` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-const` | E: `e, ty, type`; EA: `block`; LA: `us`; C: `c`; N: `arity, b, d, first, h, lvl, ps` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-app` | E: `a, body, dom, e, f, pi, ta, tf, ty`; EA: `block`; N: `b, d, first, h, h_a, h_f, h_n, ps` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-pi` | E: `body, dom, e, opened, su, sv, td, tr, ty, x`; L: `m, u, v`; EA: `block`; N: `b, d, first, h, h_d, h_dn, h_r, h_rn, ps` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-lam` | E: `body, closed, dom, e, opened, su, tb, td, ty, x`; EA: `block`; N: `b, d, first, h, h_d, h_dn, h_r, ps` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-let` | E: `body, e, opened, su, t, tt, tv, ty, v`; EA: `block`; N: `b, d, first, h, h_b, h_t, h_tn, h_v, ps` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-nat` | E: `e, ty`; EA: `block`; LA: `us`; C: `slot`; N: `b, d, first, h` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-string` | E: `e, ty`; EA: `block`; LA: `us`; C: `slot`; N: `b, d, first, h` | `NpInfer(K,b,h,d,e,ty)` | — |
| `np-infer-spine-nil` | E: `ty`; EA: `args, block`; N: `b, d, first, h, j` | `NpSpine(K,b,h,d,ty,args,j)` | — |
| `np-infer-spine-cons` | E: `a, body, dom, opened, ta, ty`; EA: `args, block`; N: `b, d, first, h, h_a, h_r, j` | `NpSpine(K,b,h,d,ty,args,j)` | — |
| `np-infer-hr-refl` | E: `e`; N: `h` | `NpHR(h,e,e)` | — |
| `np-infer-hr-beta` | E: `a, body, e, e2, l, t`; N: `h` | `NpHR(h,e,e2)` | — |
| `np-infer-hr-zeta` | E: `body, e, e2, t, v`; N: `h` | `NpHR(h,e,e2)` | — |
| `np-infer-hr-app` | E: `a, e, e2, f, g`; N: `h, h_f` | `NpHR(h,e,e2)` | — |
| `np-infer-hr-trans` | E: `e, e2, m`; N: `h, h_1, h_2` | `NpHR(h,e,e2)` | — |
| `np-infer-inert-sort` | E: `e`; L: `sort`; EA: `block`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpInert(K,s,ps,e)` | — |
| `np-infer-inert-pi` | E: `e`; L: `sort`; EA: `block`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpInert(K,s,ps,e)` | — |
| `np-infer-inert-lam` | E: `e`; L: `sort`; EA: `block`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpInert(K,s,ps,e)` | — |
| `np-infer-inert-fvar` | E: `e, head`; L: `sort`; EA: `args, block`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpInert(K,s,ps,e)` | — |
| `np-infer-inert-family` | E: `e, head`; L: `sort`; EA: `args, block`; LA: `us`; C: `c`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpInert(K,s,ps,e)` | — |
| `np-infer-inert-const` | E: `e, head`; L: `sort`; EA: `args, block`; LA: `us`; C: `c`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpInert(K,s,ps,e)` | — |
| `np-infer-hn` | E: `e, nf`; EA: `block`; N: `first, h, h_r, ps, s` | `NpHN(K,s,ps,h,e,nf)` | — |
| `np-infer-rigid-pi` | E: `e`; L: `sort`; EA: `block`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpRigid(K,s,ps,e)` | — |
| `np-infer-rigid-fvar` | E: `e, head`; L: `sort`; EA: `args, block`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpRigid(K,s,ps,e)` | — |
| `np-infer-rigid-family` | E: `e, head`; L: `sort`; EA: `args, block`; LA: `us`; C: `c`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix, recursive, s` | `NpRigid(K,s,ps,e)` | — |
| `np-infer-def-stop` | E: `e, nf`; EA: `block`; N: `b, first, h, h_r, ps` | `NpDef(K,b,h,0,e,nf)` | — |
| `np-infer-def-delta` | E: `e, head, m, next, nf, type, unfolded, value`; EA: `args, block`; LA: `us`; C: `c`; N: `arity, b, first, h, h_n, h_r, lvl, n, ps` | `NpDef(K,b,h,n,e,nf)` | — |
| `np-infer-norm-hn` | E: `e, nf`; EA: `block`; N: `b, first, h, h_n, ps` | `NpNorm(K,b,h,e,nf)` | — |
| `np-infer-norm-def` | E: `e, nf`; EA: `block`; N: `b, first, h, h_d, n` | `NpNorm(K,b,h,e,nf)` | — |
| `np-infer-nph-sort` | E: `e`; EA: `block`; N: `b, first` | `NpNonProof(K,b,e,1)` | — |
| `np-infer-nph-pi` | E: `e`; EA: `block`; N: `b, first` | `NpNonProof(K,b,e,1)` | — |
| `np-infer-nph-lit` | E: `e`; EA: `block`; N: `b, first` | `NpNonProof(K,b,e,1)` | — |
| `np-infer-nph-fvar` | E: `e, t`; EA: `block`; N: `b, first, i, res` | `NpNonProof(K,b,e,res)` | — |
| `np-infer-nph-const` | E: `e, type`; EA: `block`; LA: `us`; C: `c`; N: `arity, b, ends, first, lvl, ps, res` | `NpNonProof(K,b,e,res)` | — |
| `np-infer-nph-app` | E: `a, e, f`; EA: `block`; N: `b, first, res` | `NpNonProof(K,b,e,res)` | — |
| `np-infer-nph-lam` | E: `body, e, t`; EA: `block`; N: `b, first, res` | `NpNonProof(K,b,e,res)` | — |
| `np-infer-nph-let` | E: `body, e, t, v`; EA: `block`; N: `b, first, res` | `NpNonProof(K,b,e,res)` | — |
| `np-infer-nph-bvar` | E: `e`; EA: `block`; N: `b, first` | `NpNonProof(K,b,e,0)` | — |
| `np-infer-nph-proj` | E: `e`; EA: `block`; N: `b, first` | `NpNonProof(K,b,e,0)` | — |
| `np-infer-ends-sort` | E: `e` | `NpEndsSort(e,1)` | — |
| `np-infer-ends-pi` | E: `body, e, t`; N: `res` | `NpEndsSort(e,res)` | — |
| `np-infer-ends-other` | E: `e` | `NpEndsSort(e,0)` | — |
| `np-infer-lams-nil` | E: `e, opened, ty`; EA: `block, ds, vs`; N: `b, d, first, h, h_r, j` | `NpInferLams(K,b,h,d,vs,e,ds,j,ty)` | — |
| `np-infer-lams-cons` | E: `body, dom, e, raw, su, td, ty, x`; EA: `block, ds, next, nil, single, vs`; N: `b, d, first, h, h_d, h_dn, h_r, j, ps` | `NpInferLams(K,b,h,d,vs,e,ds,j,ty)` | — |
| `np-infer-lams` | E: `e, leaf, ty`; EA: `block, ds, vs`; N: `b, d, first, h, h_r` | `NpInfer(K,b,h,d,e,ty)` | — |
