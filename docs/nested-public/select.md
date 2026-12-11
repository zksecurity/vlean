# Nested public certificate: `select` rules

Rule inventory of the `select` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `select.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-select-row` | E: `ty`; L: `sort`; EA: `block, ds`; LA: `lvls`; C: `ctor`; N: `first, is_prop, k, large, n_aux, n_cls, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, q, rec_prefix, recursive` | `NpRow(block,first,ctor,lvls,ds,ty)` | — |
| `np-select-rowcls-nil` | E: `ty`; EA: `block, ds`; LA: `lvls`; C: `ctor`; N: `first` | `NpRowCls(block,first,ctor,lvls,ds,ty,0)` | — |
| `np-select-rowcls-absent` | E: `ty`; EA: `block, ds`; LA: `lvls`; C: `ctor`; N: `c, first` | `NpRowCls(block,first,ctor,lvls,ds,ty,c+1)` | — |
| `np-select-rowcls-match` | E: `ty`; EA: `block, ds`; LA: `lvls`; C: `ctor`; N: `at, c, first` | `NpRowCls(block,first,ctor,lvls,ds,ty,c+1)` | — |
| `np-select-rowcls-apart` | E: `ty`; EA: `block, ds`; LA: `lvls`; C: `ctor`; N: `at, c, first` | `NpRowCls(block,first,ctor,lvls,ds,ty,c+1)` | — |
| `np-select-rowclsctor-nil` | E: `former_ty`; EA: `block, m_ds`; LA: `m_lvls`; C: `ctor, ind`; N: `c, first, j, member, n_ctors, n_idx, n_pc` | `NpRowClsCtor(block,first,c,ctor,j,0,0)` | — |
| `np-select-rowclsctor-hit` | EA: `block`; C: `ctor`; N: `c, first, j, n_f` | `NpRowClsCtor(block,first,c,ctor,j,1,j)` | — |
| `np-select-rowclsctor-miss` | EA: `block`; C: `ctor, slot`; N: `at, c, first, hit, j, n_f` | `NpRowClsCtor(block,first,c,ctor,j,hit,at)` | — |
| `np-select-keymatch` | E: `former_ty`; EA: `block, ds, m_ds`; LA: `m_lvls, us`; C: `ind`; N: `c, first, member, n_ctors, n_idx, n_pc` | `NpKeyMatch(block,first,c,us,ds)` | — |
| `np-select-keymatchno-levels` | E: `former_ty`; EA: `block, ds, m_ds`; LA: `m_lvls, us`; C: `ind`; N: `c, first, member, n_ctors, n_idx, n_pc, res` | `NpKeyMatchNo(block,first,c,us,ds)` | — |
| `np-select-keymatchno-pairs` | E: `former_ty`; EA: `block, ds, m_ds`; LA: `m_lvls, us`; C: `ind`; N: `c, first, member, n_ctors, n_idx, n_pc` | `NpKeyMatchNo(block,first,c,us,ds)` | — |
| `np-select-pairs-nil` | EA: `as, block, bs`; N: `first, j` | `NpPairs(block,first,as,bs,j)` | — |
| `np-select-pairs-cons` | E: `a, b`; EA: `as, block, bs`; N: `first, j` | `NpPairs(block,first,as,bs,j)` | — |
| `np-select-pairsno-len` | EA: `as, block, bs`; N: `first, j` | `NpPairsNo(block,first,as,bs,j)` | — |
| `np-select-pairsno-at` | E: `a, b`; EA: `as, block, bs`; N: `first, i, j` | `NpPairsNo(block,first,as,bs,j)` | — |
| `np-select-pairlit-eq` | E: `a, b, ca, cb, x`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; N: `first` | `NpPairLit(block,first,a,b)` | — |
| `np-select-pairlit-alias` | E: `a, b, ca, cb, xa, xb`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; C: `c, n`; N: `first, swap` | `NpPairLit(block,first,a,b)` | — |
| `np-select-pairno-scope` | E: `a, b`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; N: `first, w` | `NpPairNo(block,first,a,b)` | — |
| `np-select-pairno-neq-form-form` | E: `a, b, ca, cb, xa, xb`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; N: `first` | `NpPairNo(block,first,a,b)` | — |
| `np-select-pairno-neq-form-alias` | E: `a, b, ca, cb, xa, xb`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; C: `sa, sb`; N: `first` | `NpPairNo(block,first,a,b)` | — |
| `np-select-pairno-neq-alias-form` | E: `a, b, ca, cb, xa, xb`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; C: `sa, sb`; N: `first` | `NpPairNo(block,first,a,b)` | — |
| `np-select-pairno-neq-alias-alias` | E: `a, b, ca, cb, xa, xb`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; C: `sa, sb`; N: `first` | `NpPairNo(block,first,a,b)` | — |
| `np-select-alias` | E: `c_ty, n_ty, value`; L: `s`; EA: `all, block, ctors`; C: `c, n`; N: `c_arity, c_lvl, first, n_arity, n_idx, n_lvl, nparams` | `NpAlias(block,first,n,c)` | — |
| `np-select-aliasno-same` | EA: `block`; C: `n`; N: `first` | `NpAliasNo(block,first,n,n)` | — |
| `np-select-aliasno-notdefn` | EA: `block`; C: `c, n`; N: `first` | `NpAliasNo(block,first,n,c)` | — |
| `np-select-aliasno-badval` | E: `ty, value`; EA: `block`; C: `c, n`; N: `arity, first, lvl, w` | `NpAliasNo(block,first,n,c)` | — |
| `np-select-aliasno-notind` | EA: `block`; C: `c, n`; N: `first` | `NpAliasNo(block,first,n,c)` | — |
| `np-select-aliasno-arity-n` | E: `ty, value`; EA: `block`; C: `c, n`; N: `arity, first, lvl, w` | `NpAliasNo(block,first,n,c)` | — |
| `np-select-aliasno-arity-c` | E: `ty`; EA: `all, block, ctors`; C: `c, n`; N: `arity, first, lvl, n_idx, nparams, w` | `NpAliasNo(block,first,n,c)` | — |
| `np-select-aliasno-sort` | E: `c_ty, n_ty, value`; L: `s, t`; EA: `all, block, ctors`; C: `c, n`; N: `c_arity, c_lvl, first, n_arity, n_idx, n_lvl, nparams` | `NpAliasNo(block,first,n,c)` | — |
| `np-select-rowref` | E: `a, b, body, ty, ty_d, ty_n`; L: `sort`; EA: `block, fvs`; C: `slot`; N: `c, first, is_prop, j, k, large, n_aux, n_cls, n_f, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, q, rec_prefix, recursive, s` | `NpRowRef(block,first,c,j,ty)` | — |
| `np-select-rowrefleaf-nil` | E: `ty, ty_d, ty_n`; EA: `block`; C: `slot`; N: `c, first, i, j, n_f, s` | `NpRowRefLeaf(block,first,c,j,ty,i)` | — |
| `np-select-rowrefleaf-ord` | E: `ty`; EA: `block`; N: `c, first, i, j, t, tele` | `NpRowRefLeaf(block,first,c,j,ty,i)` | — |
| `np-select-rowrefleaf-rec` | E: `app, head, l, t_former_ty, ty, ty_d, ty_n`; L: `elim, sort`; EA: `block, bs, chs, holes, largs, member_apps, names, params, phs, pre, recs, t_holes, t_m_ds`; LA: `id_lv, rec_lv, sh_lv, t_m_lvls, us`; C: `slot, t_ind`; N: `c, first, i, is_prop, j, k, large, n_aux, n_cls, n_f, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, q, rec_prefix, recursive, s, t, t_member, t_n_ctors, t_n_idx, t_n_pc, tele` | `NpRowRefLeaf(block,first,c,j,ty,i)` | — |
| `np-select-telerel-nil` | E: `a, b, ty_d, ty_n`; EA: `block`; C: `slot`; N: `c, first, i, j, n_f, s` | `NpTeleRel(block,first,c,j,i,a,b)` | — |
| `np-select-telerel-none` | E: `a, a1, a2, b, b1, b2`; EA: `block`; N: `c, first, i, j, t, tele` | `NpTeleRel(block,first,c,j,i,a,b)` | — |
| `np-select-telerel-some` | E: `a, a1, a2, b, b1, b2, t_former_ty`; EA: `block, t_m_ds`; LA: `t_m_lvls`; C: `t_ind`; N: `c, first, i, j, t, t_member, t_n_ctors, t_n_idx, t_n_pc, tele` | `NpTeleRel(block,first,c,j,i,a,b)` | — |
| `np-select-fieldrel-leaf` | E: `a, b, h`; EA: `ds, xs, ys`; N: `n` | `NpFieldRel(n,0,a,b)` | — |
| `np-select-fieldrel-pi` | E: `a, a1, a2, b, b2`; N: `k, n` | `NpFieldRel(n,k,a,b)` | — |
| `np-select-canonleaf` | E: `l, rest, te, ty, w`; EA: `bs, cf, ws`; N: `d, i, n_f, tele` | `NpCanonLeaf(d,n_f,ty,i,tele,bs,l)` | — |
| `np-select-rowmatch-nil` | E: `ty, ty_d, ty_n`; EA: `block`; C: `slot`; N: `c, first, i, j, n_f, s` | `NpRowMatch(block,first,c,j,ty,i)` | — |
| `np-select-rowmatch-ord` | E: `ty`; EA: `block`; N: `c, first, i, j, t, tele` | `NpRowMatch(block,first,c,j,ty,i)` | — |
| `np-select-rowmatch-rec` | E: `head, l, t_former_ty, ty, ty_d, ty_n`; L: `sort`; EA: `block, bs, largs, pre, t_m_ds`; LA: `t_m_lvls, us`; C: `slot, t_ind`; N: `c, first, i, is_prop, j, k, large, n_aux, n_cls, n_f, n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, q, rec_prefix, recursive, s, t, t_member, t_n_ctors, t_n_idx, t_n_pc, tele` | `NpRowMatch(block,first,c,j,ty,i)` | — |
