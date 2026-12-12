# Nested public certificate: `level` rules

Rule inventory of the `level` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `level.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-level-neq-kind` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-param` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-succ` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-max-l` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-max-r` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-imax-l` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-neq-imax-r` | L: `l, r` | `ClNeq(l,r)` | — |
| `np-level-lvneqa-nil-cons` | LA: `us, vs` | `NpLvNeqA(us,vs)` | — |
| `np-level-lvneqa-cons-nil` | LA: `us, vs` | `NpLvNeqA(us,vs)` | — |
| `np-level-lvneqa-head` | L: `a, b`; LA: `nil, ru, rv, su, sv, us, vs` | `NpLvNeqA(us,vs)` | — |
| `np-level-lvneqa-tail` | L: `a`; LA: `nil, ru, rv, single, us, vs` | `NpLvNeqA(us,vs)` | — |
| `np-level-lconcat-nil` | LA: `a, b` | `LConcat(a,b)=a` | — |
| `np-level-lconcat-snoc` | L: `x`; LA: `a, b, out, p, q` | `LConcat(a,b)=out` | — |
| `np-level-subst-zero` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-succ` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-max` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-imax` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-hit` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-subst-keep` | L: `l, out`; LA: `us` | `NpLSubst(l,us)=out` | — |
| `np-level-substa-nil` | LA: `out, us, vs` | `NpLSubstA(vs,us)=out` | — |
| `np-level-substa-cons` | L: `a, a_prime`; LA: `nil, out, rest, rest_prime, single, single_prime, us, vs` | `NpLSubstA(vs,us)=out` | — |
| `np-level-subst1-zero` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-succ` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-max` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-imax` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-subst1-hit` | L: `l, v`; N: `p` | `NpLSubst1(l,p,v)=v` | — |
| `np-level-subst1-keep` | L: `l, out, v`; N: `p` | `NpLSubst1(l,p,v)=out` | — |
| `np-level-comb-zl` | L: `a, b` | `ClComb(a,b)=b` | — |
| `np-level-comb-zr` | L: `a, b` | `ClComb(a,b)=a` | — |
| `np-level-comb-succ` | L: `a, b, out` | `ClComb(a,b)=out` | — |
| `np-level-comb-max` | L: `a, b, out` | `ClComb(a,b)=out` | — |
| `np-level-simp-zero` | L: `l, out` | `ClSimp(l)=out` | — |
| `np-level-simp-param` | L: `l, out` | `ClSimp(l)=out` | — |
| `np-level-simp-succ` | L: `l, out` | `ClSimp(l)=out` | — |
| `np-level-simp-max` | L: `l, out, xs, ys` | `ClSimp(l)=out` | — |
| `np-level-simp-imax-z` | L: `l, ls, rs` | `ClSimp(l)=rs` | — |
| `np-level-simp-imax-one` | L: `l, ls, rs` | `ClSimp(l)=rs` | — |
| `np-level-simp-imax-rz` | L: `l, ls, out, rs` | `ClSimp(l)=out` | — |
| `np-level-simp-imax-rsucc` | L: `l, ls, out, rs` | `ClSimp(l)=out` | — |
| `np-level-simp-imax-keep` | L: `l, ls, out, rs` | `ClSimp(l)=out` | — |
| `np-level-leq-fuel0` | L: `l, r`; N: `diff` | `ClLeq(0,l,r,diff)=0` | — |
| `np-level-leq-ztrue` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=2` | — |
| `np-level-leq-zfalse` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=1` | — |
| `np-level-leq-pp` | L: `l, r`; N: `diff, f, res` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-pz` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=1` | — |
| `np-level-leq-zp` | L: `l, r`; N: `diff, f, res` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-succl` | L: `l, r`; N: `diff, f, res` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-succr` | L: `l, r`; N: `diff, f, res` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-maxl-t` | L: `l, r`; N: `diff, f, res` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-maxl-f` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=1` | — |
| `np-level-leq-maxl-n` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=0` | — |
| `np-level-leq-pmax-t` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=2` | — |
| `np-level-leq-pmax-f` | L: `l, r`; N: `diff, f, res` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-pmax-n` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=0` | — |
| `np-level-leq-zmax-t` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=2` | — |
| `np-level-leq-zmax-f` | L: `l, r`; N: `diff, f, res` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-zmax-n` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=0` | — |
| `np-level-leq-imaxeq` | L: `l, r`; N: `diff, f` | `ClLeq(f,l,r,diff)=2` | — |
| `np-level-leq-ir-pl` | L: `l, r`; N: `diff, f, res, w` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-ir-pr` | L: `l, r`; N: `diff, f, res, w` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-ir-ii` | L: `l, l2, r`; N: `diff, f, res, w` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-ir-im` | L: `l, m, ms, r`; N: `diff, f, res, w` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-ir-rii` | L: `l, r, r2`; N: `diff, f, res, w` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-ir-rim` | L: `l, m, ms, r`; N: `diff, f, res, w` | `ClLeq(f,l,r,diff)=res` | — |
| `np-level-leq-ir-none` | L: `l, r`; N: `diff, f, w` | `ClLeq(f,l,r,diff)=0` | — |
| `np-level-bc-first-stop` | L: `l, l0, ls0, r, r0, rs0, z`; N: `diff, f, p, res` | `ClByCases(f,p,l,r,diff)=res` | — |
| `np-level-bc-second` | L: `l, l0, l1, ls0, ls1, r, r0, r1, rs0, rs1, sp, z`; N: `diff, f, p, res` | `ClByCases(f,p,l,r,diff)=res` | — |
| `np-level-leqtop` | L: `l, ls, r, rs`; N: `res` | `ClLeqTop(l,r)=res` | — |
| `np-level-eq-id` | L: `l, r` | `ClEq(l,r)=2` | — |
| `np-level-eq-simp` | L: `l, r, s` | `ClEq(l,r)=2` | — |
| `np-level-eq-leq-t` | L: `l, ls, r, rs`; N: `res` | `ClEq(l,r)=res` | — |
| `np-level-eq-leq-f` | L: `l, ls, r, rs`; N: `res` | `ClEq(l,r)=res` | — |
| `np-level-eql-both-end` | LA: `us, vs`; N: `j` | `ClEqL(us,vs,j)=2` | — |
| `np-level-eql-one-end` | LA: `us, vs`; N: `j, side` | `ClEqL(us,vs,j)=1` | — |
| `np-level-eql-step-t` | L: `a, b`; LA: `us, vs`; N: `j, res` | `ClEqL(us,vs,j)=res` | — |
| `np-level-eql-step-stop` | L: `a, b`; LA: `us, vs`; N: `j, res` | `ClEqL(us,vs,j)=res` | — |
| `np-level-never` | L: `l`; N: `bit` | `ClNever(l)=bit` | — |
| `np-level-lvleq-id` | E: `a, b` | `NpLvlEq(a,b)` | — |
| `np-level-lvleq-sort` | E: `a, b` | `NpLvlEq(a,b)` | — |
| `np-level-lvleq-const` | E: `a, b` | `NpLvlEq(a,b)` | — |
| `np-level-lvleq-app` | E: `a, b` | `NpLvlEq(a,b)` | — |
| `np-level-lvleq-lam` | E: `a, b` | `NpLvlEq(a,b)` | — |
| `np-level-lvleq-pi` | E: `a, b` | `NpLvlEq(a,b)` | — |
| `np-level-lvleq-let` | E: `a, b` | `NpLvlEq(a,b)` | — |
| `np-level-lvleq-proj` | E: `a, b` | `NpLvlEq(a,b)` | — |
