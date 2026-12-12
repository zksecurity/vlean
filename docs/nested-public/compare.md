# Nested public certificate: `compare` rules

Rule inventory of the `compare` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `compare.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-compare-cmp-scalar` | E: `x, y`; EA: `block`; N: `b, d, first, fuel, h, h_s` | `NpCmp(K,b,h,fuel,d,x,y)` | — |
| `np-compare-cmp-pi` | E: `a, a2, bx, by, x, y`; EA: `block, nil`; N: `b, d, first, fuel, h, h_t` | `NpCmp(K,b,h,fuel,d,x,y)` | — |
| `np-compare-tele-next` | E: `a, a2, bx, by, fv, left, opened, t, t2, x, y`; EA: `block, fvs, fvs_prime, nil, one`; N: `b, d, first, fuel, h, h_d, h_r` | `NpTele(K,b,h,fuel,d,fvs,a,x,a2,y)` | — |
| `np-compare-tele-last` | E: `a, a2, fv, left, opened, ox, oy, x, y`; EA: `block, fvs, fvs_prime, nil, one`; N: `b, d, first, fuel, h, h_b, h_d` | `NpTele(K,b,h,fuel,d,fvs,a,x,a2,y)` | — |
| `np-compare-scalar-levels` | E: `x, y`; EA: `block`; N: `b, first, h` | `NpScalar(K,b,h,x,y)` | — |
| `np-compare-scalar-wrapper` | E: `a, b1, bb, ctype, cvalue, head, inner, partial, pb, second, su, sv, type, value, wrapped`; L: `level, pu, v`; EA: `block`; LA: `nil, us`; C: `c`; N: `b, first, h, lvl, ps` | `NpScalar(K,b,h,type,wrapped)` | — |
| `np-compare-scalar-wrapper-rev` | E: `a, b1, bb, ctype, cvalue, head, inner, partial, pb, second, su, sv, type, value, wrapped`; L: `level, pu, v`; EA: `block`; LA: `nil, us`; C: `c`; N: `b, first, h, lvl, ps` | `NpScalar(K,b,h,wrapped,type)` | — |
| `np-compare-scalar-wrapper-alias` | E: `a, alias_type, b1, bb, body, ctype, cvalue, head, inner, partial, pb, second, su, sv, type, value, wrapped`; L: `alias_sort, level, pu, v`; EA: `block`; LA: `nil, us`; C: `alias, c`; N: `alias_lvl, b, first, h, lvl, ps` | `NpScalar(K,b,h,type,wrapped)` | — |
| `np-compare-scalar-wrapper-alias-rev` | E: `a, alias_type, b1, bb, body, ctype, cvalue, head, inner, partial, pb, second, su, sv, type, value, wrapped`; L: `alias_sort, level, pu, v`; EA: `block`; LA: `nil, us`; C: `alias, c`; N: `alias_lvl, b, first, h, lvl, ps` | `NpScalar(K,b,h,wrapped,type)` | — |
| `np-compare-scalar-alias` | E: `cnst, ctype, type`; L: `u`; EA: `block`; LA: `nil`; C: `c`; N: `b, first, h, lvl, ps` | `NpScalar(K,b,h,cnst,type)` | — |
| `np-compare-scalar-alias-rev` | E: `cnst, ctype, type`; L: `u`; EA: `block`; LA: `nil`; C: `c`; N: `b, first, h, lvl, ps` | `NpScalar(K,b,h,type,cnst)` | — |
| `np-compare-scalar-head-left` | E: `type, x, y`; EA: `block`; N: `b, first, h, h_x, h_y, ps` | `NpScalar(K,b,h,x,y)` | — |
| `np-compare-scalar-head-right` | E: `type, x, y`; EA: `block`; N: `b, first, h, h_x, h_y, ps` | `NpScalar(K,b,h,x,y)` | — |
| `np-compare-ls-refl` | E: `e` | `NpLS(e,e)` | — |
| `np-compare-ls-sort` | E: `x, y`; L: `u, v` | `NpLS(x,y)` | — |
| `np-compare-ls-pi` | E: `a, a2, bx, by, x, y` | `NpLS(x,y)` | — |
| `np-compare-at` | E: `x, y`; EA: `block`; N: `b, d, first, fuel, h_c` | `NpCmpAt(K,b,d,x,y)` | — |
| `np-compare-stream-cmp` | E: `x, y`; EA: `block`; N: `b, d, first, h` | `NpStream(K,b,h,d,x,y)` | — |
| `np-compare-stream-lam` | E: `t, t2, x, xb, y, yb`; EA: `block, nil`; N: `b, d, first, h, h_l, n` | `NpStream(K,b,h,d,x,y)` | — |
| `np-compare-lam-peel` | E: `a, a2, cx, cy, fv, left, opened, t1, t2, x, y`; EA: `block, fvs, fvs_prime, nil, one`; N: `b, d, first, h, h_r, n` | `NpLamTele(K,b,h,n,d,fvs,t1,x,t2,y)` | — |
| `np-compare-lam-stop` | E: `body, fv, left, opened, t1, t2, ty, x, y`; EA: `block, fvs, fvs_prime, nil, one`; N: `b, d, first, h, h_i` | `NpLamTele(K,b,h,0,d,fvs,t1,x,t2,y)` | — |
