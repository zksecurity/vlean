# Nested public certificate: `apart` rules

Rule inventory of the `apart` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `apart.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-apart-key-lv` | E: `former_ty`; EA: `block, ds, m_ds`; LA: `m_lvls, us`; C: `ind`; N: `c, first, member, n_ctors, n_idx, n_pc` | `NpKeyApart(block,first,c,us,ds)` | — |
| `np-apart-key-params` | E: `former_ty`; L: `elim`; EA: `block, chs, ds, holes, m_ds, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, m_lvls, rec_lv, sh_lv, us`; C: `ind`; N: `c, first, h, member, n_ctors, n_idx, n_pc` | `NpKeyApart(block,first,c,us,ds)` | — |
| `np-apart-params-here` | E: `a, b`; EA: `as, block, bs`; N: `d, first, h, h_prime, j` | `NpParamsApart(block,first,h,d,as,bs,j)` | — |
| `np-apart-params-skip` | E: `a, b`; EA: `as, block, bs`; N: `d, first, h, h_prime, j` | `NpParamsApart(block,first,h,d,as,bs,j)` | — |
| `np-apart-params-shortl` | E: `b`; EA: `as, block, bs`; N: `d, first, h, j` | `NpParamsApart(block,first,h,d,as,bs,j)` | — |
| `np-apart-params-shortr` | E: `a`; EA: `as, block, bs`; N: `d, first, h, j` | `NpParamsApart(block,first,h,d,as,bs,j)` | — |
| `np-apart-param-open-abvar` | E: `a, b`; EA: `block`; N: `d, first, h` | `NpParamApart(block,first,h,d,a,b)` | — |
| `np-apart-param-open-bbvar` | E: `a, b`; EA: `block`; N: `d, first, h` | `NpParamApart(block,first,h,d,a,b)` | — |
| `np-apart-param-open-afvar` | E: `a, b`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; N: `d, first, h` | `NpParamApart(block,first,h,d,a,b)` | — |
| `np-apart-param-open-bfvar` | E: `a, b`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; N: `d, first, h` | `NpParamApart(block,first,h,d,a,b)` | — |
| `np-apart-param-rigid` | E: `a, b, ca, cb, xa, xb`; L: `elim`; EA: `block, chs, holes, member_apps, names, params, phs, recs, t_holes`; LA: `id_lv, rec_lv, sh_lv`; N: `d, first, h, h_prime` | `NpParamApart(block,first,h,d,a,b)` | — |
| `np-apart-at-direct` | E: `x, y`; EA: `block`; N: `d, first, h` | `NpApart(block,first,h,d,x,y)` | — |
| `np-apart-at-spine` | E: `f, x, y`; EA: `block, xs, ys`; N: `d, first, h, h_prime` | `NpApart(block,first,h,d,x,y)` | — |
| `np-apart-at-heads` | E: `f, g, x, y`; EA: `block, xs, ys`; N: `d, first, h` | `NpApart(block,first,h,d,x,y)` | — |
| `np-apart-args-here` | E: `a, b`; EA: `as, block, bs`; N: `d, first, h, h_prime, j` | `NpApartArgs(block,first,h,d,as,bs,j)` | — |
| `np-apart-args-skip` | E: `a, b`; EA: `as, block, bs`; N: `d, first, h, h_prime, j` | `NpApartArgs(block,first,h,d,as,bs,j)` | — |
| `np-apart-pair-left` | E: `tx, ty, x, y`; EA: `block`; N: `d, first, hx, hy` | `NpApartPair(block,first,d,x,y)` | — |
| `np-apart-pair-right` | E: `tx, ty, x, y`; EA: `block`; N: `d, first, hx, hy` | `NpApartPair(block,first,d,x,y)` | — |
| `np-apart-headsat-left` | E: `x, y`; EA: `block`; N: `d, first` | `NpApartHeads(block,first,d,x,y)` | — |
| `np-apart-headsat-right` | E: `x, y`; EA: `block`; N: `d, first` | `NpApartHeads(block,first,d,x,y)` | — |
| `np-apart-headdata` | E: `s, t, x`; L: `u, z`; EA: `block`; N: `d, first, h1, h2` | `NpHeadData(block,first,d,x)` | — |
| `np-apart-direct-fvars` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-consts` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-fvar-const` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-const-fvar` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-fvar-app` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-app-fvar` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-const-app` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-app-const` | E: `x, y` | `NpDirect(x,y)` | — |
| `np-apart-direct-lengths` | E: `f, g, x, y`; EA: `xs, ys` | `NpDirect(x,y)` | — |
| `np-apart-inert-fvar` | E: `x`; EA: `block`; N: `first` | `NpApartInert(block,first,x)` | — |
| `np-apart-inert-family` | E: `x`; EA: `block`; N: `first` | `NpApartInert(block,first,x)` | — |
| `np-apart-inert-app` | E: `x`; EA: `block`; N: `first` | `NpApartInert(block,first,x)` | — |
