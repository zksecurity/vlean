# Nested public certificate: `shift` rules

Rule inventory of the `shift` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `shift.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-shift-inst1-skip` | E: `e, v`; N: `d` | `NpInst1(e,v,d)=e` | — |
| `np-shift-inst1-eq` | E: `e, v`; N: `d` | `NpInst1(e,v,d)=v` | — |
| `np-shift-inst1-gt` | E: `e, out, v`; N: `d, i` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-app` | E: `a, a_prime, e, f, f_prime, out, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-lam` | E: `b, b_prime, e, out, t, t_prime, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-pi` | E: `b, b_prime, e, out, t, t_prime, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-let` | E: `b, b_prime, e, out, t, t_prime, v, x, x_prime`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-inst1-proj` | E: `e, out, t, t_prime, v`; N: `d` | `NpInst1(e,v,d)=out` | — |
| `np-shift-instl-skip` | E: `e`; EA: `vs`; N: `d` | `NpInstL(e,vs,d)=e` | — |
| `np-shift-instl-hit` | E: `e, out, x`; EA: `p, vs`; N: `d, j` | `NpInstL(e,vs,d)=out` | — |
| `np-shift-instl-high` | E: `e, out`; EA: `vs`; N: `d, j` | `NpInstL(e,vs,d)=out` | — |
| `np-shift-instl-app` | E: `a, a_prime, e, f, f_prime, out`; EA: `vs`; N: `d` | `NpInstL(e,vs,d)=out` | — |
| `np-shift-instl-lam` | E: `b, b_prime, e, out, t, t_prime`; EA: `vs`; N: `d` | `NpInstL(e,vs,d)=out` | — |
| `np-shift-instl-pi` | E: `b, b_prime, e, out, t, t_prime`; EA: `vs`; N: `d` | `NpInstL(e,vs,d)=out` | — |
| `np-shift-instl-let` | E: `b, b_prime, e, out, t, t_prime, x, x_prime`; EA: `vs`; N: `d` | `NpInstL(e,vs,d)=out` | — |
| `np-shift-instl-proj` | E: `e, out, t, t_prime`; EA: `vs`; N: `d` | `NpInstL(e,vs,d)=out` | — |
| `np-shift-lift-skip` | E: `e`; N: `c, n` | `NpLift(e,n,c)=e` | — |
| `np-shift-lift-var` | E: `e, out`; N: `c, i, n` | `NpLift(e,n,c)=out` | — |
| `np-shift-lift-app` | E: `a, a_prime, e, f, f_prime, out`; N: `c, n` | `NpLift(e,n,c)=out` | — |
| `np-shift-lift-lam` | E: `b, b_prime, e, out, t, t_prime`; N: `c, n` | `NpLift(e,n,c)=out` | — |
| `np-shift-lift-pi` | E: `b, b_prime, e, out, t, t_prime`; N: `c, n` | `NpLift(e,n,c)=out` | — |
| `np-shift-lift-let` | E: `b, b_prime, e, out, t, t_prime, x, x_prime`; N: `c, n` | `NpLift(e,n,c)=out` | — |
| `np-shift-lift-proj` | E: `e, out, t, t_prime`; N: `c, n` | `NpLift(e,n,c)=out` | — |
| `np-shift-instlift-skip` | E: `e`; EA: `vs`; N: `d` | `NpInstLift(e,vs,d)=e` | — |
| `np-shift-instlift-hit` | E: `e, out, x`; EA: `vs`; N: `d, j` | `NpInstLift(e,vs,d)=out` | — |
| `np-shift-instlift-high` | E: `e, out`; EA: `vs`; N: `d, j` | `NpInstLift(e,vs,d)=out` | — |
| `np-shift-instlift-app` | E: `a, a_prime, e, f, f_prime, out`; EA: `vs`; N: `d` | `NpInstLift(e,vs,d)=out` | — |
| `np-shift-instlift-lam` | E: `b, b_prime, e, out, t, t_prime`; EA: `vs`; N: `d` | `NpInstLift(e,vs,d)=out` | — |
| `np-shift-instlift-pi` | E: `b, b_prime, e, out, t, t_prime`; EA: `vs`; N: `d` | `NpInstLift(e,vs,d)=out` | — |
| `np-shift-instlift-let` | E: `b, b_prime, e, out, t, t_prime, x, x_prime`; EA: `vs`; N: `d` | `NpInstLift(e,vs,d)=out` | — |
| `np-shift-instlift-proj` | E: `e, out, t, t_prime`; EA: `vs`; N: `d` | `NpInstLift(e,vs,d)=out` | — |
| `np-shift-drop-zero` | E: `e` | `NpDrop(e,0)=e` | — |
| `np-shift-drop-step` | E: `e, e_prime, out, z`; N: `n` | `NpDrop(e,n)=out` | — |
| `np-shift-abs1-skip` | E: `e`; N: `i, k` | `NpAbs1(e,i,k)=e` | — |
| `np-shift-abs1-hit` | E: `e, out`; N: `i, k` | `NpAbs1(e,i,k)=out` | — |
| `np-shift-abs1-keep` | E: `e`; N: `i, idx, k` | `NpAbs1(e,i,k)=e` | — |
| `np-shift-abs1-app` | E: `a, a_prime, e, f, f_prime, out`; N: `i, k` | `NpAbs1(e,i,k)=out` | — |
| `np-shift-abs1-lam` | E: `b, b_prime, e, out, t, t_prime`; N: `i, k` | `NpAbs1(e,i,k)=out` | — |
| `np-shift-abs1-pi` | E: `b, b_prime, e, out, t, t_prime`; N: `i, k` | `NpAbs1(e,i,k)=out` | — |
| `np-shift-abs1-let` | E: `b, b_prime, e, out, t, t_prime, x, x_prime`; N: `i, k` | `NpAbs1(e,i,k)=out` | — |
| `np-shift-abs1-proj` | E: `e, out, t, t_prime`; N: `i, k` | `NpAbs1(e,i,k)=out` | — |
| `np-shift-abspre-zero` | E: `e`; N: `c` | `NpAbsPre(0,c,e)=e` | — |
| `np-shift-abspre-step` | E: `e, e_prime, out`; N: `c, n` | `NpAbsPre(n,c,e)=out` | — |
| `np-shift-linst-skip` | E: `e`; LA: `us` | `NpLInst(e,us)=e` | — |
| `np-shift-linst-fvar` | E: `e, out, t, t_prime`; LA: `us` | `NpLInst(e,us)=out` | — |
| `np-shift-linst-sort` | E: `e, out`; L: `u, u_prime`; LA: `us` | `NpLInst(e,us)=out` | — |
| `np-shift-linst-const` | E: `e, out`; LA: `ls, ls_prime, us` | `NpLInst(e,us)=out` | — |
| `np-shift-linst-app` | E: `a, a_prime, e, f, f_prime, out`; LA: `us` | `NpLInst(e,us)=out` | — |
| `np-shift-linst-lam` | E: `b, b_prime, e, out, t, t_prime`; LA: `us` | `NpLInst(e,us)=out` | — |
| `np-shift-linst-pi` | E: `b, b_prime, e, out, t, t_prime`; LA: `us` | `NpLInst(e,us)=out` | — |
| `np-shift-linst-let` | E: `b, b_prime, e, out, t, t_prime, x, x_prime`; LA: `us` | `NpLInst(e,us)=out` | — |
| `np-shift-linst-proj` | E: `e, out, t, t_prime`; LA: `us` | `NpLInst(e,us)=out` | — |
| `np-shift-map-nil` | EA: `ea, xs, ys`; LA: `la`; N: `n1, n2, n3, op` | `NpMap(op,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-inst1` | E: `v, x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(1,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-lift` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(2,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-liftj` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(3,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-drop` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(4,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-droplift` | E: `x, y, z`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(5,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-abspre` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(6,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-repf` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(7,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-linst` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(8,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-fvtype-fvar` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(9,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-fvtype-other` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(9,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-instlift` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(10,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-map-erase` | E: `x, y`; EA: `ea, xp, xs, yp, ys`; LA: `la`; N: `n1, n2, n3` | `NpMap(11,n1,n2,n3,ea,la,xs)=ys` | — |
| `np-shift-closet-nil` | E: `body`; EA: `ds`; N: `i, j` | `NpCloseT(ds,j,i,body)=body` | — |
| `np-shift-closet-cons` | E: `abs, body, dom, inner, out`; EA: `ds`; N: `i, j` | `NpCloseT(ds,j,i,body)=out` | — |
| `np-shift-closel-nil` | E: `body`; EA: `ds`; N: `i, j` | `NpCloseL(ds,j,i,body)=body` | — |
| `np-shift-closel-cons` | E: `abs, body, dom, inner, out`; EA: `ds`; N: `i, j` | `NpCloseL(ds,j,i,body)=out` | — |
